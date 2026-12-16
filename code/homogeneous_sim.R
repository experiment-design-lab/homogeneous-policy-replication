## Monte Carlo study for the multi-arm partial-interference manuscript
##
## Run this file with code/ as the working directory. Examples:
##
##   Rscript homogeneous_sim.R --mode=fresh --workers=4
##   Rscript homogeneous_sim.R --mode=resume --workers=4
##   Rscript homogeneous_sim.R --mode=fresh --smoke
##   Rscript render_homogeneous_outputs.R
##
## From RStudio, set an explicit run configuration before sourcing:
##
##   options(homogeneous_sim = list(mode = "fresh", workers = 4L))
##   source("homogeneous_sim.R")
##
## Environment variables with prefix HOMOGENEOUS_SIM_ provide a third
## interface; see resolve_run_options() below. A mode is deliberately required:
## the script never loads a legacy workspace or silently reuses cached results.

assert_code_working_directory <- function() {
  required <- c(
    "homogeneous_sim.R",
    "../data",
    "../paper/figures",
    "../paper/tables"
  )
  missing <- required[!file.exists(required)]
  if (length(missing) > 0L) {
    stop(
      paste0(
        "Run homogeneous_sim.R with code/ as the working directory. Missing: ",
        paste(missing, collapse = ", ")
      ),
      call. = FALSE
    )
  }
}

assert_code_working_directory()

parse_bool <- function(x, name) {
  if (is.logical(x) && length(x) == 1L && !is.na(x)) {
    return(x)
  }
  x <- tolower(as.character(x))
  if (length(x) != 1L || is.na(x) || !x %in% c("true", "false", "1", "0", "yes", "no")) {
    stop(name, " must be TRUE or FALSE.", call. = FALSE)
  }
  x %in% c("true", "1", "yes")
}

parse_positive_integer <- function(x, name) {
  value <- suppressWarnings(as.numeric(x))
  if (length(value) != 1L || is.na(value) || !is.finite(value) ||
      value < 1 || value > .Machine$integer.max || value != floor(value)) {
    stop(name, " must be a positive integer.", call. = FALSE)
  }
  as.integer(value)
}

parse_cli <- function(args) {
  out <- list()
  for (arg in args) {
    if (arg %in% c("--smoke", "--overwrite")) {
      out[[sub("^--", "", arg)]] <- TRUE
      next
    }
    if (grepl("^--no-", arg)) {
      out[[sub("^--no-", "", arg)]] <- FALSE
      next
    }
    if (!grepl("^--[^=]+=", arg)) {
      stop("Unknown argument: ", arg, call. = FALSE)
    }
    pieces <- strsplit(sub("^--", "", arg), "=", fixed = TRUE)[[1L]]
    key <- pieces[[1L]]
    value <- paste(pieces[-1L], collapse = "=")
    if (!key %in% c("mode", "workers", "iterations", "checkpoint", "base-seed")) {
      stop("Unknown argument: ", arg, call. = FALSE)
    }
    out[[gsub("-", "_", key, fixed = TRUE)]] <- value
  }
  out
}

first_nonempty <- function(...) {
  values <- list(...)
  for (value in values) {
    if (!is.null(value) && length(value) == 1L && !is.na(value) && nzchar(as.character(value))) {
      return(value)
    }
  }
  NULL
}

resolve_run_options <- function() {
  rstudio <- getOption("homogeneous_sim", default = list())
  if (!is.list(rstudio)) {
    stop("options('homogeneous_sim') must be a list.", call. = FALSE)
  }
  cli <- parse_cli(commandArgs(trailingOnly = TRUE))

  mode <- first_nonempty(
    cli$mode,
    Sys.getenv("HOMOGENEOUS_SIM_MODE", unset = NA_character_),
    rstudio$mode
  )
  if (is.null(mode) || !mode %in% c("fresh", "resume")) {
    stop(
      paste0(
        "Choose an explicit run mode: --mode=fresh or --mode=resume. ",
        "In RStudio, use options(homogeneous_sim = list(mode = 'fresh'))."
      ),
      call. = FALSE
    )
  }

  smoke_raw <- first_nonempty(
    cli$smoke,
    Sys.getenv("HOMOGENEOUS_SIM_SMOKE", unset = NA_character_),
    rstudio$smoke,
    FALSE
  )
  overwrite_raw <- first_nonempty(
    cli$overwrite,
    Sys.getenv("HOMOGENEOUS_SIM_OVERWRITE", unset = NA_character_),
    rstudio$overwrite,
    FALSE
  )
  workers_raw <- first_nonempty(
    cli$workers,
    Sys.getenv("HOMOGENEOUS_SIM_WORKERS", unset = NA_character_),
    rstudio$workers,
    1L
  )
  iterations_raw <- first_nonempty(
    cli$iterations,
    Sys.getenv("HOMOGENEOUS_SIM_ITERATIONS", unset = NA_character_),
    rstudio$iterations
  )
  base_seed_raw <- first_nonempty(
    cli$base_seed,
    Sys.getenv("HOMOGENEOUS_SIM_BASE_SEED", unset = NA_character_),
    rstudio$base_seed,
    1234L
  )
  checkpoint <- first_nonempty(
    cli$checkpoint,
    Sys.getenv("HOMOGENEOUS_SIM_CHECKPOINT", unset = NA_character_),
    rstudio$checkpoint
  )

  list(
    mode = mode,
    smoke = parse_bool(smoke_raw, "smoke"),
    overwrite = parse_bool(overwrite_raw, "overwrite"),
    workers = parse_positive_integer(workers_raw, "workers"),
    iterations = if (is.null(iterations_raw)) NULL else
      parse_positive_integer(iterations_raw, "iterations"),
    base_seed = parse_positive_integer(base_seed_raw, "base_seed"),
    checkpoint = checkpoint
  )
}

run_options <- resolve_run_options()

if (!run_options$smoke && !is.null(run_options$iterations)) {
  stop(
    "Custom iteration counts are allowed only with --smoke; production uses 1,000 iterations.",
    call. = FALSE
  )
}
if (run_options$mode == "resume" && run_options$overwrite) {
  stop("--overwrite cannot be combined with --mode=resume.", call. = FALSE)
}

required_packages <- c("ggplot2", "scales", "xtable")
missing_packages <- required_packages[
  !vapply(required_packages, requireNamespace, logical(1L), quietly = TRUE)
]
if (length(missing_packages) > 0L) {
  stop(
    "Install required package(s) before running: ",
    paste(missing_packages, collapse = ", "),
    call. = FALSE
  )
}

production_config <- list(
  schema_version = 2L,
  n_clusters = 100L,
  units_per_cluster = 50L,
  n_iterations = 1000L,
  rho_u = c(0, 0.1, 0.3, 0.5, 0.8),
  interference = c(0, 0.1, 0.5, 1),
  total_concentration = c(
    0.001, 0.01, 0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6,
    0.7, 0.8, 0.9, 1, 2, 3, 10, 1000
  ),
  base_seed = run_options$base_seed,
  arm_codes = c(control = 0L, high = 1L, low = 2L),
  beta = c(control = 5, high = 7.5, low = 2.5),
  delta = structure(
    c(0.5, 1, 2.5, -0.5, -1, -2.5),
    dim = c(3L, 2L),
    dimnames = list(c("control", "high", "low"), c("high", "low"))
  ),
  rank_tolerance = 1e-10,
  max_assignment_attempts = 10000L
)

if (run_options$smoke) {
  simulation_config <- production_config
  simulation_config$n_clusters <- 12L
  simulation_config$units_per_cluster <- 8L
  simulation_config$n_iterations <- if (is.null(run_options$iterations)) 4L else run_options$iterations
  simulation_config$rho_u <- c(0, 0.3)
  simulation_config$interference <- c(0, 0.1)
  simulation_config$total_concentration <- c(0.001, 0.5, 1000)
} else {
  simulation_config <- production_config
}

validate_simulation_config <- function(config) {
  stopifnot(
    config$n_clusters >= 2L,
    config$units_per_cluster >= 2L,
    config$n_iterations >= 1L,
    all(config$rho_u >= 0 & config$rho_u < 1),
    all(config$interference >= 0),
    all(config$total_concentration > 0),
    identical(unname(config$arm_codes), c(0L, 1L, 2L)),
    identical(names(config$arm_codes), c("control", "high", "low")),
    identical(dim(config$delta), c(3L, 2L)),
    config$rank_tolerance > 0,
    config$max_assignment_attempts >= 1L
  )
  rho_t <- 1 / (config$total_concentration + 1)
  stopifnot(all(rho_t > 0 & rho_t < 1))
  invisible(TRUE)
}

validate_simulation_config(simulation_config)

hash_object <- function(object) {
  path <- tempfile("homogeneous-sim-hash-", fileext = ".rds")
  on.exit(unlink(path), add = TRUE)
  saveRDS(object, path, version = 2)
  unname(tools::md5sum(path))
}

source_hash <- unname(tools::md5sum("homogeneous_sim.R"))
config_signature <- hash_object(simulation_config)
current_runtime <- list(
  R_version = R.version.string,
  platform = R.version$platform,
  RNG_kind = RNGkind(),
  package_versions = setNames(
    lapply(required_packages, function(package) {
      as.character(utils::packageVersion(package))
    }),
    required_packages
  )
)
runtime_signature <- hash_object(current_runtime)

if (run_options$smoke) {
  smoke_root <- file.path(tempdir(), paste0("homogeneous-sim-smoke-", Sys.getpid()))
  dir.create(file.path(smoke_root, "figures"), recursive = TRUE, showWarnings = FALSE)
  dir.create(file.path(smoke_root, "tables"), recursive = TRUE, showWarnings = FALSE)
  checkpoint_path <- file.path(smoke_root, "homogeneous_sims_smoke.rds")
  artifact_root <- smoke_root
  if (!is.null(run_options$checkpoint)) {
    stop("Smoke mode uses an isolated temporary checkpoint; do not supply --checkpoint.", call. = FALSE)
  }
} else {
  checkpoint_path <- if (is.null(run_options$checkpoint)) {
    "../data/homogeneous_sims.rds"
  } else {
    run_options$checkpoint
  }
  artifact_root <- "../paper"
}

format_utc <- function(time = Sys.time()) {
  format(time, "%Y-%m-%dT%H:%M:%SZ", tz = "UTC")
}

atomic_save_rds <- function(object, path) {
  parent <- dirname(path)
  if (!dir.exists(parent)) {
    dir.create(parent, recursive = TRUE, showWarnings = FALSE)
  }
  temporary <- paste0(path, ".tmp-", Sys.getpid())
  on.exit(if (file.exists(temporary)) unlink(temporary), add = TRUE)
  saveRDS(object, temporary, version = 3, compress = "xz")
  if (.Platform$OS.type == "windows" && file.exists(path)) {
    backup <- paste0(path, ".backup-", Sys.getpid())
    on.exit(if (file.exists(backup)) unlink(backup), add = TRUE)
    if (!file.rename(path, backup)) {
      stop("Could not stage the prior checkpoint for replacement: ", path, call. = FALSE)
    }
    if (!file.rename(temporary, path)) {
      file.rename(backup, path)
      stop("Could not move the new checkpoint into place: ", path, call. = FALSE)
    }
    unlink(backup)
  } else if (!file.rename(temporary, path)) {
    stop("Could not atomically move checkpoint into place: ", path, call. = FALSE)
  }
  invisible(path)
}

new_bundle <- function() {
  list(
    schema_version = simulation_config$schema_version,
    state = "running",
    config = simulation_config,
    config_signature = config_signature,
    source = list(file = "code/homogeneous_sim.R", md5 = source_hash),
    metadata = list(
      started_utc = format_utc(),
      updated_utc = format_utc(),
      completed_utc = NULL,
      runtime = current_runtime,
      runtime_signature = runtime_signature,
      workers_requested = run_options$workers,
      run_mode = run_options$mode,
      smoke = run_options$smoke
    ),
    cells = list(),
    session_info = NULL
  )
}

if (run_options$mode == "fresh") {
  if (file.exists(checkpoint_path) && !run_options$overwrite) {
    stop(
      "Checkpoint already exists: ", checkpoint_path,
      ". Use --mode=resume, or explicitly add --overwrite to start over.",
      call. = FALSE
    )
  }
  bundle <- new_bundle()
  atomic_save_rds(bundle, checkpoint_path)
} else {
  if (!file.exists(checkpoint_path)) {
    stop("Resume requested, but checkpoint does not exist: ", checkpoint_path, call. = FALSE)
  }
  bundle <- readRDS(checkpoint_path)
  if (!is.list(bundle) || !identical(bundle$schema_version, simulation_config$schema_version)) {
    stop("Checkpoint has an unsupported schema.", call. = FALSE)
  }
  if (!identical(bundle$config_signature, config_signature) ||
      !identical(bundle$config, simulation_config)) {
    stop("Checkpoint configuration does not match this run.", call. = FALSE)
  }
  if (!identical(bundle$source$md5, source_hash)) {
    stop(
      "Checkpoint source hash differs from code/homogeneous_sim.R; start a fresh run.",
      call. = FALSE
    )
  }
  if (!identical(bundle$metadata$runtime_signature, runtime_signature) ||
      !identical(bundle$metadata$runtime, current_runtime)) {
    stop(
      "Checkpoint runtime (R, RNG, platform, or package versions) differs; start a fresh run.",
      call. = FALSE
    )
  }
  bundle$metadata$workers_requested <- run_options$workers
  bundle$metadata$run_mode <- "resume"
  bundle$metadata$updated_utc <- format_utc()
}

## Gamma(alpha) in log space. For alpha < 1, the identity
## Gamma(alpha) = Gamma(alpha + 1) * U^(1/alpha) avoids rgamma() underflow.
log_gamma_shape <- function(shape, n) {
  if (length(shape) != 1L || !is.finite(shape) || shape <= 0) {
    stop("Dirichlet shapes must be positive and finite.", call. = FALSE)
  }
  if (shape < 1) {
    u <- pmax(runif(n), .Machine$double.xmin)
    log(rgamma(n, shape = shape + 1)) + log(u) / shape
  } else {
    draws <- rgamma(n, shape = shape)
    if (any(!is.finite(draws) | draws <= 0)) {
      stop("Nonpositive or nonfinite gamma draw.", call. = FALSE)
    }
    log(draws)
  }
}

rdirichlet_logspace <- function(n, alpha) {
  if (length(n) != 1L || n < 1L || n != floor(n)) {
    stop("n must be a positive integer.", call. = FALSE)
  }
  if (length(alpha) < 2L || any(!is.finite(alpha)) || any(alpha <= 0)) {
    stop("alpha must contain at least two positive finite values.", call. = FALSE)
  }
  log_x <- vapply(alpha, log_gamma_shape, numeric(n), n = n)
  if (n == 1L) {
    log_x <- matrix(log_x, nrow = 1L)
  }
  row_max <- apply(log_x, 1L, max)
  x <- exp(log_x - row_max)
  out <- x / rowSums(x)
  if (any(!is.finite(out)) || any(out < 0) ||
      max(abs(rowSums(out) - 1)) > 1e-12) {
    stop("Log-space Dirichlet sampler failed an invariant.", call. = FALSE)
  }
  out
}

validate_dirichlet_sampler <- function() {
  set.seed(872341L)
  for (kappa in c(0.001, 1, 1000)) {
    alpha <- rep(kappa / 3, 3L)
    p <- rdirichlet_logspace(4000L, alpha)
    expected_rho <- 1 / (kappa + 1)
    empirical_rho <- stats::var(p[, 1L]) /
      (mean(p[, 1L]) * (1 - mean(p[, 1L])))
    if (max(abs(colMeans(p) - 1 / 3)) > 0.04 ||
        abs(empirical_rho - expected_rho) > 0.04) {
      stop(
        "Dirichlet sampler moment check failed at total concentration ",
        format(kappa),
        call. = FALSE
      )
    }
  }
  invisible(TRUE)
}

validate_dirichlet_sampler()

stable_cell_seed <- function(cell_id, base_seed) {
  modulus <- 2147483646
  value <- as.double(base_seed %% modulus)
  for (byte in utf8ToInt(enc2utf8(cell_id))) {
    value <- (value * 131 + byte) %% modulus
  }
  as.integer(value + 1)
}

cell_id <- function(rho_u, interference, total_concentration) {
  paste0(
    "rho_u=", sprintf("%.17g", rho_u),
    "|c=", sprintf("%.17g", interference),
    "|kappa=", sprintf("%.17g", total_concentration)
  )
}

grid <- expand.grid(
  rho_u = simulation_config$rho_u,
  interference = simulation_config$interference,
  total_concentration = simulation_config$total_concentration,
  KEEP.OUT.ATTRS = FALSE,
  stringsAsFactors = FALSE
)
grid$rho_t <- 1 / (grid$total_concentration + 1)
grid$cell_id <- mapply(
  cell_id,
  grid$rho_u,
  grid$interference,
  grid$total_concentration,
  USE.NAMES = FALSE
)
grid$seed <- vapply(
  grid$cell_id,
  stable_cell_seed,
  integer(1L),
  base_seed = simulation_config$base_seed
)
stopifnot(!anyDuplicated(grid$cell_id), !anyDuplicated(grid$seed))

draw_assignment <- function(config, total_concentration) {
  n_clusters <- config$n_clusters
  units_per_cluster <- config$units_per_cluster
  probabilities <- rdirichlet_logspace(
    n_clusters,
    rep(total_concentration / 3, 3L)
  )
  arm <- unlist(
    lapply(
      seq_len(n_clusters),
      function(j) sample.int(
        3L,
        size = units_per_cluster,
        replace = TRUE,
        prob = probabilities[j, ]
      ) - 1L
    ),
    use.names = FALSE
  )
  counts <- tabulate(arm + 1L, nbins = 3L)
  list(
    arm = arm,
    probabilities = probabilities,
    valid = all(counts > 0L),
    counts = counts
  )
}

draw_valid_assignment <- function(config, total_concentration) {
  for (attempt in seq_len(config$max_assignment_attempts)) {
    assignment <- draw_assignment(config, total_concentration)
    if (assignment$valid) {
      assignment$initial_valid <- attempt == 1L
      assignment$n_attempts <- attempt
      return(assignment)
    }
  }
  stop(
    "Failed to draw an assignment with positive counts in every arm after ",
    config$max_assignment_attempts,
    " attempts.",
    call. = FALSE
  )
}

## Direct HC1 clustered sandwich calculation. On a full-rank fit, the finite-
## sample factors below match sandwich::vcovCL(..., type = "HC1", cadjust = TRUE).
## The generalized inverse also permits inference for estimable contrasts when
## individual exposure coefficients are aliased.
cluster_robust_fit <- function(X, y, cluster, rank_tolerance) {
  if (!is.matrix(X) || nrow(X) != length(y) || length(cluster) != length(y)) {
    stop("Invalid dimensions supplied to cluster_robust_fit().", call. = FALSE)
  }
  n <- nrow(X)
  p <- ncol(X)
  cross_x <- crossprod(X)
  eig <- eigen(cross_x, symmetric = TRUE)
  max_eigenvalue <- max(eig$values)
  keep <- eig$values > max_eigenvalue * rank_tolerance
  rank <- sum(keep)
  if (rank < 1L || n <= rank) {
    stop("Regression has no residual degrees of freedom.", call. = FALSE)
  }
  basis <- eig$vectors[, keep, drop = FALSE]
  inverse_cross_x <- basis %*%
    (t(basis) / eig$values[keep])
  beta <- as.vector(inverse_cross_x %*% crossprod(X, y))
  residual <- as.vector(y - X %*% beta)
  scores <- rowsum(X * residual, cluster, reorder = FALSE)
  n_clusters <- nrow(scores)
  if (n_clusters < 2L) {
    stop("Cluster-robust covariance requires at least two clusters.", call. = FALSE)
  }
  correction <- (n_clusters / (n_clusters - 1)) * ((n - 1) / (n - rank))
  covariance <- correction * inverse_cross_x %*%
    crossprod(scores) %*%
    inverse_cross_x
  covariance <- (covariance + t(covariance)) / 2
  if (any(!is.finite(beta)) || any(!is.finite(covariance))) {
    stop("Nonfinite regression result.", call. = FALSE)
  }
  list(
    coefficients = beta,
    covariance = covariance,
    row_space_basis = basis,
    rank = rank,
    n_columns = p
  )
}

evaluate_contrast <- function(fit, contrast, tolerance) {
  contrast <- as.numeric(contrast)
  projection <- fit$row_space_basis %*%
    crossprod(fit$row_space_basis, contrast)
  estimability_error <- sqrt(sum((contrast - projection)^2))
  estimable <- estimability_error <= tolerance * (1 + sqrt(sum(contrast^2)))
  if (!estimable) {
    return(list(estimable = FALSE, estimate = NA_real_, se = NA_real_))
  }
  estimate <- sum(contrast * fit$coefficients)
  variance <- as.numeric(crossprod(contrast, fit$covariance %*% contrast))
  if (variance < -1e-10) {
    stop("A contrast has materially negative estimated variance.", call. = FALSE)
  }
  se <- sqrt(max(variance, 0))
  if (!is.finite(estimate) || !is.finite(se)) {
    stop("Nonfinite contrast result.", call. = FALSE)
  }
  list(estimable = TRUE, estimate = estimate, se = se)
}

simulate_outcomes <- function(config, assignment, rho_u, interference) {
  n_clusters <- config$n_clusters
  units_per_cluster <- config$units_per_cluster
  cluster <- rep(seq_len(n_clusters), each = units_per_cluster)
  arm <- assignment$arm
  cluster_arm_counts <- matrix(
    tabulate(
      (cluster - 1L) * 3L + arm + 1L,
      nbins = n_clusters * 3L
    ),
    nrow = n_clusters,
    ncol = 3L,
    byrow = TRUE
  )
  exposure <- cluster_arm_counts / units_per_cluster
  p_high <- exposure[cluster, 2L]
  p_low <- exposure[cluster, 3L]
  arm_index <- arm + 1L
  mean_y <- config$beta[arm_index] + interference * (
    config$delta[arm_index, "high"] * p_high +
      config$delta[arm_index, "low"] * p_low
  )
  cluster_variance <- if (rho_u == 0) 0 else rho_u / (1 - rho_u)
  cluster_error <- rnorm(n_clusters, sd = sqrt(cluster_variance))
  y <- mean_y + cluster_error[cluster] + rnorm(length(arm), sd = 1)
  list(
    y = y,
    arm = arm,
    cluster = cluster,
    p_high = p_high,
    p_low = p_low
  )
}

estimate_dm <- function(data, tolerance) {
  X <- cbind(
    control = as.numeric(data$arm == 0L),
    high = as.numeric(data$arm == 1L),
    low = as.numeric(data$arm == 2L)
  )
  fit <- cluster_robust_fit(X, data$y, data$cluster, tolerance)
  stopifnot(fit$rank == 3L)
  contrasts <- rbind(
    high = c(-1, 1, 0),
    low = c(-1, 0, 1)
  )
  results <- lapply(
    seq_len(nrow(contrasts)),
    function(i) evaluate_contrast(fit, contrasts[i, ], tolerance)
  )
  if (!all(vapply(results, `[[`, logical(1L), "estimable"))) {
    stop("A DM contrast was not estimable after the valid-count redraw.", call. = FALSE)
  }
  list(
    estimate = vapply(results, `[[`, numeric(1L), "estimate"),
    se = vapply(results, `[[`, numeric(1L), "se")
  )
}

estimate_lm_with_fallback <- function(data, dm, tolerance) {
  X <- cbind(
    arm_control = as.numeric(data$arm == 0L),
    arm_high = as.numeric(data$arm == 1L),
    arm_low = as.numeric(data$arm == 2L),
    control_x_high = as.numeric(data$arm == 0L) * data$p_high,
    high_x_high = as.numeric(data$arm == 1L) * data$p_high,
    low_x_high = as.numeric(data$arm == 2L) * data$p_high,
    control_x_low = as.numeric(data$arm == 0L) * data$p_low,
    high_x_low = as.numeric(data$arm == 1L) * data$p_low,
    low_x_low = as.numeric(data$arm == 2L) * data$p_low
  )
  fit <- cluster_robust_fit(X, data$y, data$cluster, tolerance)
  contrasts <- rbind(
    high = c(-1, 1, 0, 0, 1, 0, 0, 0, 0),
    low = c(-1, 0, 1, 0, 0, 0, 0, 0, 1)
  )
  results <- lapply(
    seq_len(nrow(contrasts)),
    function(i) evaluate_contrast(fit, contrasts[i, ], tolerance)
  )
  estimable <- vapply(results, `[[`, logical(1L), "estimable")
  estimate <- dm$estimate
  se <- dm$se
  if (any(estimable)) {
    estimate[estimable] <- vapply(
      results[estimable],
      `[[`,
      numeric(1L),
      "estimate"
    )
    se[estimable] <- vapply(results[estimable], `[[`, numeric(1L), "se")
  }
  list(
    estimate = estimate,
    se = se,
    fallback = !estimable,
    rank = fit$rank,
    full_rank = fit$rank == fit$n_columns
  )
}

true_gate <- function(config, interference) {
  c(
    high = config$beta[["high"]] +
      interference * config$delta["high", "high"] -
      config$beta[["control"]],
    low = config$beta[["low"]] +
      interference * config$delta["low", "low"] -
      config$beta[["control"]]
  )
}

summarize_cell <- function(
    cell,
    estimates,
    standard_errors,
    coverage,
    fallback,
    model_rank,
    initial_valid,
    assignment_attempts,
    truth) {
  methods <- dimnames(estimates)$method
  arms <- dimnames(estimates)$arm
  n_iterations <- dim(estimates)[[1L]]
  arm_summary <- do.call(
    rbind,
    lapply(methods, function(method) {
      do.call(
        rbind,
        lapply(seq_along(arms), function(a) {
          values <- estimates[, method, a]
          errors <- values - truth[[a]]
          ses <- standard_errors[, method, a]
          covered <- coverage[, method, a]
          stopifnot(
            length(values) == n_iterations,
            all(is.finite(values)),
            all(is.finite(ses)),
            all(ses >= 0),
            all(covered %in% c(FALSE, TRUE))
          )
          bias <- mean(errors)
          data.frame(
            method = method,
            arm = arms[[a]],
            true_effect = truth[[a]],
            mean_estimate = mean(values),
            signed_bias = bias,
            absolute_bias = abs(bias),
            empirical_variance = if (length(values) > 1L) stats::var(values) else 0,
            mean_estimated_se = mean(ses),
            rmse = sqrt(mean(errors^2)),
            coverage = mean(covered),
            n_retained = length(values),
            stringsAsFactors = FALSE
          )
        }))
    })
  )
  rownames(arm_summary) <- NULL

  method_summary <- do.call(
    rbind,
    lapply(methods, function(method) {
      rows <- arm_summary[arm_summary$method == method, ]
      data.frame(
        method = method,
        mean_absolute_arm_bias = mean(rows$absolute_bias),
        average_arm_rmse = mean(rows$rmse),
        mean_estimated_se = mean(rows$mean_estimated_se),
        mean_coverage = mean(rows$coverage),
        stringsAsFactors = FALSE
      )
    })
  )
  rownames(method_summary) <- NULL

  list(
    cell = as.list(cell[c(
      "cell_id", "rho_u", "interference", "total_concentration", "rho_t", "seed"
    )]),
    arm_summary = arm_summary,
    method_summary = method_summary,
    diagnostics = list(
      initial_valid_rate = mean(initial_valid),
      total_redraws = sum(assignment_attempts - 1L),
      mean_assignment_attempts = mean(assignment_attempts),
      lm_fallback_any_rate = mean(rowSums(fallback) > 0L),
      lm_fallback_rate_by_arm = setNames(colMeans(fallback), colnames(fallback)),
      lm_full_rank_rate = mean(model_rank == 9L),
      lm_rank_distribution = as.list(table(model_rank))
    )
  )
}

run_cell <- function(cell, config) {
  set.seed(cell$seed)
  n_iterations <- config$n_iterations
  methods <- c("lm", "dm")
  arms <- c("high", "low")
  estimates <- array(
    NA_real_,
    dim = c(n_iterations, length(methods), length(arms)),
    dimnames = list(iteration = NULL, method = methods, arm = arms)
  )
  standard_errors <- estimates
  coverage <- array(
    FALSE,
    dim = dim(estimates),
    dimnames = dimnames(estimates)
  )
  fallback <- matrix(
    FALSE,
    nrow = n_iterations,
    ncol = length(arms),
    dimnames = list(iteration = NULL, arm = arms)
  )
  model_rank <- integer(n_iterations)
  initial_valid <- logical(n_iterations)
  assignment_attempts <- integer(n_iterations)
  truth <- true_gate(config, cell$interference)

  for (iteration in seq_len(n_iterations)) {
    assignment <- draw_valid_assignment(config, cell$total_concentration)
    data <- simulate_outcomes(
      config,
      assignment,
      cell$rho_u,
      cell$interference
    )
    dm <- estimate_dm(data, config$rank_tolerance)
    lm <- estimate_lm_with_fallback(data, dm, config$rank_tolerance)

    estimates[iteration, "dm", ] <- dm$estimate
    standard_errors[iteration, "dm", ] <- dm$se
    estimates[iteration, "lm", ] <- lm$estimate
    standard_errors[iteration, "lm", ] <- lm$se
    fallback[iteration, ] <- lm$fallback
    model_rank[[iteration]] <- lm$rank
    initial_valid[[iteration]] <- assignment$initial_valid
    assignment_attempts[[iteration]] <- assignment$n_attempts

    for (method in methods) {
      lower <- estimates[iteration, method, ] -
        1.96 * standard_errors[iteration, method, ]
      upper <- estimates[iteration, method, ] +
        1.96 * standard_errors[iteration, method, ]
      coverage[iteration, method, ] <- lower <= truth & truth <= upper
    }
  }

  if (anyNA(estimates) || anyNA(standard_errors) || anyNA(coverage) ||
      any(!is.finite(estimates)) || any(!is.finite(standard_errors))) {
    stop("A retained simulation result is missing or nonfinite.", call. = FALSE)
  }

  summarize_cell(
    cell,
    estimates,
    standard_errors,
    coverage,
    fallback,
    model_rank,
    initial_valid,
    assignment_attempts,
    truth
  )
}

safe_run_cell <- function(cell, config) {
  tryCatch(
    list(ok = TRUE, value = run_cell(cell, config)),
    error = function(error) list(
      ok = FALSE,
      cell_id = cell$cell_id,
      message = conditionMessage(error)
    )
  )
}

completed_ids <- names(bundle$cells)
pending <- grid[!grid$cell_id %in% completed_ids, , drop = FALSE]

if (nrow(pending) > 0L) {
  batches <- split(
    seq_len(nrow(pending)),
    ceiling(seq_len(nrow(pending)) / run_options$workers)
  )
  for (batch_indices in batches) {
    rows <- lapply(
      batch_indices,
      function(index) as.list(pending[index, , drop = FALSE])
    )
    if (run_options$workers > 1L && .Platform$OS.type != "windows") {
      results <- parallel::mclapply(
        rows,
        safe_run_cell,
        config = simulation_config,
        mc.cores = min(run_options$workers, length(rows)),
        mc.preschedule = FALSE,
        mc.set.seed = FALSE
      )
    } else {
      if (run_options$workers > 1L && .Platform$OS.type == "windows") {
        warning("Parallel fork unavailable on Windows; running this batch sequentially.")
      }
      results <- lapply(rows, safe_run_cell, config = simulation_config)
    }
    failed <- !vapply(results, `[[`, logical(1L), "ok")
    if (any(failed)) {
      messages <- vapply(
        results[failed],
        function(result) paste0(result$cell_id, ": ", result$message),
        character(1L)
      )
      stop("Simulation cell failed:\n", paste(messages, collapse = "\n"), call. = FALSE)
    }
    for (result in results) {
      id <- result$value$cell$cell_id
      bundle$cells[[id]] <- result$value
    }
    bundle$metadata$updated_utc <- format_utc()
    atomic_save_rds(bundle, checkpoint_path)
  }
}

expected_ids <- grid$cell_id
if (!setequal(names(bundle$cells), expected_ids)) {
  stop("Checkpoint is incomplete after the simulation loop.", call. = FALSE)
}
bundle$cells <- bundle$cells[expected_ids]
bundle$state <- "complete"
bundle$metadata$completed_utc <- format_utc()
bundle$metadata$updated_utc <- format_utc()
bundle$session_info <- capture.output(sessionInfo())
atomic_save_rds(bundle, checkpoint_path)

cell_result <- function(rho_u, interference, total_concentration) {
  id <- cell_id(rho_u, interference, total_concentration)
  result <- bundle$cells[[id]]
  if (is.null(result)) {
    stop("Missing result cell: ", id, call. = FALSE)
  }
  result
}

method_row <- function(result, method) {
  row <- result$method_summary[result$method_summary$method == method, , drop = FALSE]
  stopifnot(nrow(row) == 1L)
  row
}

render_xtable <- function(matrix, caption, label, header_commands, path, alignment, options) {
  xt <- xtable::xtable(
    matrix,
    caption = caption,
    floating = TRUE,
    latex.environments = "center",
    align = c("c", paste0("tabular = ", substr(alignment, 1L, 1L)), rep("r", ncol(matrix) - 1L)),
    label = label,
    hline.after = NULL,
    digits = rep(3, ncol(matrix) + 1L)
  )
  add_to_row <- list(
    pos = list(0, 0),
    command = header_commands
  )
  print(
    xt,
    include.rownames = FALSE,
    file = path,
    sanitize.text.function = function(x) x,
    add.to.row = add_to_row,
    include.colnames = FALSE,
    hline.after = c(-1, nrow(matrix)),
    comment = FALSE,
    table.placement = "htbp",
    tabular.environment = "adjustbox"
  )
  text <- readLines(path, warn = FALSE)
  begin <- grep("^\\\\begin\\{adjustbox\\}", text)
  end <- grep("^\\\\end\\{adjustbox\\}", text)
  if (length(begin) != 1L || length(end) != 1L) {
    stop("Unexpected xtable wrapper in ", path, call. = FALSE)
  }
  text[begin] <- paste0(
    "\\begin{adjustbox}{", options, "}\n",
    "\\begin{tabular}{", alignment, "}"
  )
  text[end] <- "\\end{tabular}\n\\end{adjustbox}"
  writeLines(text, path)
}

render_publication_outputs <- function() {
  figure_dir <- file.path(artifact_root, "figures")
  table_dir <- file.path(artifact_root, "tables")
  stopifnot(dir.exists(figure_dir), dir.exists(table_dir))

  preferred_kappa <- c(0.01, 0.9, 1000)
  selected_kappa <- preferred_kappa[
    preferred_kappa %in% simulation_config$total_concentration
  ]
  if (length(selected_kappa) != length(preferred_kappa)) {
    selected_kappa <- simulation_config$total_concentration
  }
  detailed <- matrix(
    NA_real_,
    ncol = 15L,
    nrow = length(simulation_config$interference) *
      length(simulation_config$rho_u) * length(selected_kappa)
  )
  row <- 0L
  for (interference in simulation_config$interference) {
    for (rho_u in simulation_config$rho_u) {
      for (kappa in selected_kappa) {
        row <- row + 1L
        result <- cell_result(rho_u, interference, kappa)
        lm <- method_row(result, "lm")
        dm <- method_row(result, "dm")
        truth <- setNames(
          result$arm_summary$true_effect[result$arm_summary$method == "lm"],
          result$arm_summary$arm[result$arm_summary$method == "lm"]
        )
        detailed[row, ] <- c(
          rho_u,
          interference,
          1 / (kappa + 1),
          truth[["high"]],
          truth[["low"]],
          lm$mean_absolute_arm_bias,
          dm$mean_absolute_arm_bias,
          lm$average_arm_rmse,
          dm$average_arm_rmse,
          lm$mean_estimated_se,
          dm$mean_estimated_se,
          lm$mean_coverage,
          dm$mean_coverage,
          result$diagnostics$initial_valid_rate,
          result$diagnostics$lm_fallback_any_rate
        )
      }
    }
  }

  render_xtable(
    detailed,
    caption = paste0(
      "Simulation results. Bias, RMSE, estimated SE, and coverage are ",
      "arithmetic means across the two treatment-versus-control arms; ",
      "the last two columns report the initial valid-assignment rate and ",
      "the rate at which at least one LM-with-fallback contrast used DM."
    ),
    label = "table:homogeneous_sims",
    header_commands = c(
      "&&&&&\\multicolumn{2}{c}{Mean absolute arm bias} & \\multicolumn{2}{c}{Mean arm RMSE} & \\multicolumn{2}{c}{Mean arm estimated SE} & \\multicolumn{2}{c}{Mean arm coverage} && \\\\\n",
      "$\\rho_u$ & $c$ & $\\rho_T$ & $\\Psi_1^{\\mathrm{GATE}}$ & $\\Psi_2^{\\mathrm{GATE}}$ & LM+FB & DM & LM+FB & DM & LM+FB & DM & LM+FB & DM & $\\widehat{\\Pr}(\\mathcal V_D)$ & LM fallback \\\\\n"
    ),
    path = file.path(table_dir, "homogeneous_sim_results.tex"),
    alignment = "rrrrrrrrrrrrrrr",
    options = "totalheight=\\textheight-6\\baselineskip,width=\\textwidth,keepaspectratio"
  )

  summary_matrix <- matrix(
    NA_real_,
    ncol = 14L,
    nrow = length(simulation_config$interference) * length(simulation_config$rho_u)
  )
  row <- 0L
  for (interference in simulation_config$interference) {
    for (rho_u in simulation_config$rho_u) {
      row <- row + 1L
      candidates <- lapply(
        simulation_config$total_concentration,
        function(kappa) cell_result(rho_u, interference, kappa)
      )
      lm_rmse <- vapply(candidates, function(x) method_row(x, "lm")$average_arm_rmse, numeric(1L))
      dm_rmse <- vapply(candidates, function(x) method_row(x, "dm")$average_arm_rmse, numeric(1L))
      lm_result <- candidates[[which.min(lm_rmse)]]
      dm_result <- candidates[[which.min(dm_rmse)]]
      lm <- method_row(lm_result, "lm")
      dm <- method_row(dm_result, "dm")
      truth <- setNames(
        lm_result$arm_summary$true_effect[lm_result$arm_summary$method == "lm"],
        lm_result$arm_summary$arm[lm_result$arm_summary$method == "lm"]
      )
      summary_matrix[row, ] <- c(
        rho_u,
        interference,
        truth[["high"]],
        truth[["low"]],
        lm_result$cell$rho_t,
        dm_result$cell$rho_t,
        lm$mean_absolute_arm_bias,
        dm$mean_absolute_arm_bias,
        lm$average_arm_rmse,
        dm$average_arm_rmse,
        lm$mean_estimated_se,
        dm$mean_estimated_se,
        lm$mean_coverage,
        dm$mean_coverage
      )
    }
  }

  render_xtable(
    summary_matrix,
    caption = paste0(
      "Simulation results, minimum RMSE $\\rho_T$. Bias, RMSE, estimated SE, ",
      "and coverage are arithmetic means across the two ",
      "treatment-versus-control arms."
    ),
    label = "table:homogeneous_sims_summary",
    header_commands = c(
      "&&&&\\multicolumn{2}{c}{Optimal $\\rho_T(\\bar \\alpha)$} &\\multicolumn{2}{c}{Mean absolute arm bias} & \\multicolumn{2}{c}{Mean arm RMSE} & \\multicolumn{2}{c}{Mean arm estimated SE} & \\multicolumn{2}{c}{Mean arm coverage} \\\\\n",
      "$\\rho_u$ & $c$ & $\\Psi_1^{\\mathrm{GATE}}$ & $\\Psi_2^{\\mathrm{GATE}}$ & LM+FB & DM & LM+FB & DM & LM+FB & DM & LM+FB & DM & LM+FB & DM \\\\\n"
    ),
    path = file.path(table_dir, "homogeneous_sim_results_summary.tex"),
    alignment = "rrrrrrrrrrrrrr",
    options = "width=\\textwidth"
  )

  preferred_plot_rho_u <- c(0.1, 0.3, 0.5)
  plot_rho_u <- preferred_plot_rho_u[
    preferred_plot_rho_u %in% simulation_config$rho_u
  ]
  if (run_options$smoke || length(plot_rho_u) == 0L) {
    plot_rho_u <- simulation_config$rho_u
  }
  plot_interference <- if (0.1 %in% simulation_config$interference) {
    0.1
  } else {
    simulation_config$interference[[1L]]
  }
  plot_rows <- do.call(
    rbind,
    lapply(plot_rho_u, function(rho_u) {
      do.call(
        rbind,
        lapply(simulation_config$total_concentration, function(kappa) {
          result <- cell_result(rho_u, plot_interference, kappa)
          data.frame(
            rho_u = rho_u,
            rho_t = result$cell$rho_t,
            method = c("LM with fallback", "Difference-in-means estimator"),
            RMSE = c(
              method_row(result, "lm")$average_arm_rmse,
              method_row(result, "dm")$average_arm_rmse
            ),
            stringsAsFactors = FALSE
          )
        }))
    })
  )
  plot_rows$method <- factor(
    plot_rows$method,
    levels = c("LM with fallback", "Difference-in-means estimator")
  )
  plot_rows$rho_u_label <- factor(
    plot_rows$rho_u,
    levels = plot_rho_u,
    labels = paste0("rho[u] == ", plot_rho_u)
  )
  minima <- do.call(
    rbind,
    lapply(split(plot_rows, list(plot_rows$rho_u_label, plot_rows$method)), function(group) {
      group[which.min(group$RMSE), c("rho_u_label", "method", "rho_t"), drop = FALSE]
    })
  )

  base_plot <- function(data, include_legend = TRUE) {
    ggplot2::ggplot(
      data,
      ggplot2::aes(x = rho_t, y = RMSE, colour = method, shape = method)
    ) +
      ggplot2::geom_point(size = 2.2) +
      ggplot2::facet_wrap(~rho_u_label, labeller = ggplot2::label_parsed) +
      ggplot2::geom_vline(
        data = minima[minima$method %in% unique(as.character(data$method)), ],
        ggplot2::aes(xintercept = rho_t, colour = method, linetype = method),
        linewidth = 0.45,
        show.legend = FALSE
      ) +
      ggplot2::scale_colour_manual(name = NULL, values = c(
        "LM with fallback" = "grey15",
        "Difference-in-means estimator" = "grey60"
      )) +
      ggplot2::scale_shape_manual(name = NULL, values = c(
        "LM with fallback" = 16,
        "Difference-in-means estimator" = 17
      )) +
      ggplot2::scale_linetype_manual(values = c(
        "LM with fallback" = "dashed",
        "Difference-in-means estimator" = "dotted"
      ), guide = "none") +
      ggplot2::theme_minimal(base_size = 11) +
      ggplot2::theme(
        legend.position = if (include_legend) "bottom" else "none",
        legend.direction = "horizontal",
        strip.background = ggplot2::element_blank(),
        strip.text = ggplot2::element_text(colour = "grey15"),
        panel.grid.major = ggplot2::element_line(colour = "grey90", linewidth = 0.4),
        panel.grid.minor = ggplot2::element_blank(),
        panel.border = ggplot2::element_rect(colour = "grey55", fill = NA, linewidth = 0.4),
        panel.spacing = grid::unit(0.7, "lines"),
        axis.title = ggplot2::element_text(colour = "black"),
        axis.text = ggplot2::element_text(colour = "grey25")
      ) +
      ggplot2::labs(x = expression(rho[T](bar(alpha))), y = "RMSE") +
      ggplot2::coord_cartesian(xlim = c(0, 1), ylim = c(0, NA)) +
      ggplot2::scale_y_continuous(breaks = scales::pretty_breaks(5))
  }

  combined <- base_plot(plot_rows, include_legend = TRUE)
  lm_plot <- base_plot(
    plot_rows[plot_rows$method == "LM with fallback", , drop = FALSE],
    include_legend = FALSE
  )
  dm_plot <- base_plot(
    plot_rows[plot_rows$method == "Difference-in-means estimator", , drop = FALSE],
    include_legend = FALSE
  )
  ggplot2::ggsave(
    file.path(figure_dir, "homog03.pdf"),
    plot = combined,
    device = grDevices::cairo_pdf,
    width = 7,
    height = 4,
    bg = "white"
  )
  ggplot2::ggsave(
    file.path(figure_dir, "homoglm03.pdf"),
    plot = lm_plot,
    device = grDevices::cairo_pdf,
    width = 7,
    height = 4,
    bg = "white"
  )
  ggplot2::ggsave(
    file.path(figure_dir, "homogdm03.pdf"),
    plot = dm_plot,
    device = grDevices::cairo_pdf,
    width = 7,
    height = 4,
    bg = "white"
  )

}

render_publication_outputs()

if (run_options$smoke) {
  smoke_summary <- do.call(
    rbind,
    lapply(bundle$cells, function(result) {
      cbind(
        as.data.frame(result$cell, stringsAsFactors = FALSE),
        result$method_summary[result$method_summary$method == "dm", , drop = FALSE],
        initial_valid_rate = result$diagnostics$initial_valid_rate,
        lm_fallback_any_rate = result$diagnostics$lm_fallback_any_rate
      )
    })
  )
  utils::write.csv(
    smoke_summary,
    file.path(artifact_root, "smoke_summary.csv"),
    row.names = FALSE
  )
}
