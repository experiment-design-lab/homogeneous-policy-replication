replication_root <- function() {
  file_arg <- grep("^--file=", commandArgs(), value = TRUE)
  if (length(file_arg) != 1L) stop("Run this script with Rscript.", call. = FALSE)
  dirname(dirname(normalizePath(sub("^--file=", "", file_arg))))
}

require_renv <- function() {
  if (!requireNamespace("renv", quietly = TRUE)) {
    stop("Install renv first: install.packages('renv').", call. = FALSE)
  }
}

use_locked_library <- function(root) {
  require_renv()
  lock <- renv::lockfile_read(file.path(root, "renv.lock"))
  library <- renv::paths$library(project = root)
  mismatches <- character()
  for (package in names(lock$Packages)) {
    description <- file.path(library, package, "DESCRIPTION")
    expected <- package_version(lock$Packages[[package]]$Version)
    if (!file.exists(description) ||
        package_version(read.dcf(description, fields = "Version")[[1L]]) != expected) {
      mismatches <- c(mismatches, package)
    }
  }
  if (length(mismatches)) {
    stop("Run Rscript scripts/setup.R first. Missing or different locked packages: ",
         paste(mismatches, collapse = ", "), call. = FALSE)
  }
  .libPaths(c(library, .Library))
  Sys.setenv(R_LIBS = library, R_LIBS_USER = library)
  if (getRversion() != package_version(lock$R$Version)) {
    warning("The recorded production R version is ", lock$R$Version,
            "; this session uses ", getRversion(), ".", call. = FALSE)
  }
  invisible(library)
}
