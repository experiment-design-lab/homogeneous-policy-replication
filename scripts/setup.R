#!/usr/bin/env Rscript
file_arg <- grep("^--file=", commandArgs(), value = TRUE)
if (length(file_arg) != 1L) stop("Run this script with Rscript.")
script_dir <- dirname(normalizePath(sub("^--file=", "", file_arg)))
source(file.path(script_dir, "environment.R"))
root <- replication_root()
Sys.setenv(RENV_PATHS_CACHE = file.path(root, "renv", "cache"),
           RENV_PATHS_SANDBOX = file.path(root, "renv", "sandbox"))
require_renv()
renv::load(project = root, quiet = TRUE)
renv::restore(
  project = root,
  library = renv::paths$library(project = root),
  lockfile = file.path(root, "renv.lock"),
  prompt = FALSE
)
use_locked_library(root)
cat("Locked project library is ready.\n")
