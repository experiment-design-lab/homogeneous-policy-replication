#!/usr/bin/env Rscript
file_arg <- grep("^--file=", commandArgs(), value = TRUE)
if (length(file_arg) != 1L) stop("Run this script with Rscript.")
script_dir <- dirname(normalizePath(sub("^--file=", "", file_arg)))
source(file.path(script_dir, "environment.R"))
root <- replication_root()
args <- commandArgs(trailingOnly = TRUE)
task <- if (length(args)) args[[1L]] else "render"
args <- if (length(args) > 1L) args[-1L] else character()
if (!task %in% c("render", "smoke", "simulate", "resume")) {
  stop("Usage: Rscript scripts/run.R [render|smoke|simulate|resume] [options]", call. = FALSE)
}
allowed <- if (task == "render") "^--bundle=.+" else if (task == "smoke") {
  "^--(workers|iterations|base-seed)=[0-9]+$"
} else "^--(workers|base-seed)=[0-9]+$|^--checkpoint=.+$|^--overwrite$"
if (any(!grepl(allowed, args))) stop("Unexpected option for ", task, ".", call. = FALSE)
use_locked_library(root)
for (directory in c("paper/figures", "paper/tables", "output")) {
  dir.create(file.path(root, directory), recursive = TRUE, showWarnings = FALSE)
}
setwd(file.path(root, "code"))
run_script <- function(script, options = character()) {
  status <- system2(file.path(R.home("bin"), "Rscript"),
                    c("--vanilla", shQuote(script), shQuote(options)))
  if (status != 0L) stop(script, " failed with status ", status, ".", call. = FALSE)
}
if (task == "render") {
  run_script("target_rho.R")
  run_script("make_stall_count_effects.R")
  run_script("render_homogeneous_outputs.R", args)
} else if (task == "smoke") {
  run_script("homogeneous_sim.R", c("--mode=fresh", "--smoke",
                                    "--iterations=12", "--workers=2", args))
} else {
  if (!any(grepl("^--checkpoint=", args))) {
    args <- c(args, "--checkpoint=../output/homogeneous_sims_rerun.rds")
  }
  checkpoint <- sub("^--checkpoint=", "", tail(grep("^--checkpoint=", args, value = TRUE), 1L))
  if (normalizePath(checkpoint, mustWork = FALSE) ==
      normalizePath("../data/homogeneous_sims.rds")) {
    stop("Keep the distributed simulation bundle unchanged; use a different checkpoint.", call. = FALSE)
  }
  run_script("homogeneous_sim.R", c(if (task == "simulate") "--mode=fresh" else "--mode=resume", args))
}
