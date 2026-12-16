## Render the publication-facing homogeneous-simulation figure and tables.
##
## Run this file with code/ as the working directory after completing
## homogeneous_sim.R. It reads the saved production summaries, verifies their
## provenance, and changes presentation only; it does not simulate data or
## modify the result bundle.

args <- commandArgs(trailingOnly = TRUE)
if (length(args) > 1L ||
    (length(args) == 1L && !grepl("^--bundle=.+", args))) {
  stop(
    "Usage: Rscript render_homogeneous_outputs.R [--bundle=PATH]",
    call. = FALSE
  )
}
bundle_path <- if (length(args) == 0L) {
  "../data/homogeneous_sims.rds"
} else {
  sub("^--bundle=", "", args)
}

required_files <- c(
  "homogeneous_sim.R",
  bundle_path,
  "../paper/figures",
  "../paper/tables"
)
missing_files <- required_files[!file.exists(required_files)]
if (length(missing_files) > 0L) {
  stop(
    "Run render_homogeneous_outputs.R with code/ as the working directory. Missing: ",
    paste(missing_files, collapse = ", "),
    call. = FALSE
  )
}

required_packages <- c("ggplot2", "scales", "xtable")
missing_packages <- required_packages[
  !vapply(required_packages, requireNamespace, logical(1L), quietly = TRUE)
]
if (length(missing_packages) > 0L) {
  stop(
    "Missing required packages: ",
    paste(missing_packages, collapse = ", "),
    call. = FALSE
  )
}

bundle <- readRDS(bundle_path)
if (!identical(bundle$state, "complete")) {
  stop("The homogeneous-simulation bundle is not complete.", call. = FALSE)
}
expected_cells <- prod(
  length(bundle$config$rho_u),
  length(bundle$config$interference),
  length(bundle$config$total_concentration)
)
if (length(bundle$cells) != expected_cells) {
  stop("The homogeneous-simulation bundle has missing or extra cells.", call. = FALSE)
}
engine_md5 <- unname(tools::md5sum("homogeneous_sim.R"))
# Require an exact match to the supported simulation-source and bundle hashes.
supported_source_pair <-
  identical(bundle$source$md5, "e1941c571b596dd9d3b762e5f9ba808e") &&
  identical(engine_md5, "77e0c13ec515d8d94ba861746d5a355d")
if (!identical(bundle$source$md5, engine_md5) && !supported_source_pair) {
  stop(
    "The saved bundle does not match code/homogeneous_sim.R; do not render mixed-provenance outputs.",
    call. = FALSE
  )
}

fallback_rates <- vapply(
  bundle$cells,
  function(result) result$diagnostics$lm_fallback_any_rate,
  numeric(1L)
)
if (any(!is.finite(fallback_rates)) || any(fallback_rates != 0)) {
  stop(
    "At least one production cell used the LM safeguard; the simplified LM labels are not appropriate.",
    call. = FALSE
  )
}

simulation_config <- bundle$config

cell_id <- function(rho_u, interference, total_concentration) {
  paste0(
    "rho_u=", sprintf("%.17g", rho_u),
    "|c=", sprintf("%.17g", interference),
    "|kappa=", sprintf("%.17g", total_concentration)
  )
}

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
  if (nrow(row) != 1L) {
    stop("Expected one summary row for method ", method, ".", call. = FALSE)
  }
  row
}

render_xtable <- function(matrix, caption, label, header_commands, path, alignment, options) {
  xt <- xtable::xtable(
    matrix,
    caption = caption,
    floating = TRUE,
    latex.environments = "center",
    align = c(
      "c",
      paste0("tabular = ", substr(alignment, 1L, 1L)),
      rep("r", ncol(matrix) - 1L)
    ),
    label = label,
    hline.after = NULL,
    digits = rep(3, ncol(matrix) + 1L)
  )
  print(
    xt,
    include.rownames = FALSE,
    file = path,
    sanitize.text.function = function(x) x,
    add.to.row = list(pos = list(0, 0), command = header_commands),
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
  text <- sub("[[:blank:]]+$", "", text)
  captions <- grepl("^\\\\caption\\{", text)
  text[captions] <- gsub("(?<=[.!?]) +(?=[A-Z])", "\n", text[captions], perl = TRUE)
  writeLines(text, path)
}

preferred_kappa <- c(0.01, 0.9, 1000)
selected_kappa <- preferred_kappa[
  preferred_kappa %in% simulation_config$total_concentration
]
if (length(selected_kappa) != length(preferred_kappa)) {
  stop("The production grid does not contain the three displayed concentrations.", call. = FALSE)
}

detailed <- matrix(
  NA_real_,
  ncol = 14L,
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
        result$diagnostics$initial_valid_rate
      )
    }
  }
}

render_xtable(
  detailed,
  caption = paste0(
    "Selected simulation results at three representative values of $\\rho_T$. ",
    "Mean absolute arm bias, RMSE, estimated SE, and coverage are arithmetic ",
    "means across the two treatment-versus-control arms; the last column ",
    "reports the initial valid-assignment rate."
  ),
  label = "table:homogeneous_sims",
  header_commands = c(
    "&&&&&\\multicolumn{2}{c}{Mean absolute arm bias} & \\multicolumn{2}{c}{Mean arm RMSE} & \\multicolumn{2}{c}{Mean arm estimated SE} & \\multicolumn{2}{c}{Mean arm coverage} & \\\\\n",
    "$\\rho_u$ & $c$ & $\\rho_T$ & $\\Psi_1^{\\mathrm{GATE}}$ & $\\Psi_2^{\\mathrm{GATE}}$ & LM & DM & LM & DM & LM & DM & LM & DM & Initial valid rate \\\\\n"
  ),
  path = "../paper/tables/homogeneous_sim_results.tex",
  alignment = "rrrrrrrrrrrrrr",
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
    lm_rmse <- vapply(
      candidates,
      function(result) method_row(result, "lm")$average_arm_rmse,
      numeric(1L)
    )
    dm_rmse <- vapply(
      candidates,
      function(result) method_row(result, "dm")$average_arm_rmse,
      numeric(1L)
    )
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
    "Simulation results at each estimator's minimum-RMSE design on the ",
    "simulated $\\rho_T$ grid. For each estimator, mean absolute arm bias, ",
    "RMSE, estimated SE, and coverage are evaluated at that estimator's ",
    "selected grid value and are arithmetic means across the two ",
    "treatment-versus-control arms."
  ),
  label = "table:homogeneous_sims_summary",
  header_commands = c(
    "&&&&\\multicolumn{2}{c}{Grid-minimizing $\\rho_T(\\bar \\alpha)$} &\\multicolumn{2}{c}{Mean absolute arm bias} & \\multicolumn{2}{c}{Mean arm RMSE} & \\multicolumn{2}{c}{Mean arm estimated SE} & \\multicolumn{2}{c}{Mean arm coverage} \\\\\n",
    "$\\rho_u$ & $c$ & $\\Psi_1^{\\mathrm{GATE}}$ & $\\Psi_2^{\\mathrm{GATE}}$ & LM & DM & LM & DM & LM & DM & LM & DM & LM & DM \\\\\n"
  ),
  path = "../paper/tables/homogeneous_sim_results_summary.tex",
  alignment = "rrrrrrrrrrrrrr",
  options = "width=\\textwidth"
)

plot_rho_u <- c(0.1, 0.3, 0.5)
if (!all(plot_rho_u %in% simulation_config$rho_u) ||
    !0.1 %in% simulation_config$interference) {
  stop("The production grid does not contain the displayed Figure 3 panels.", call. = FALSE)
}
plot_rows <- do.call(
  rbind,
  lapply(plot_rho_u, function(rho_u) {
    do.call(
      rbind,
      lapply(simulation_config$total_concentration, function(kappa) {
        result <- cell_result(rho_u, 0.1, kappa)
        data.frame(
          rho_u = rho_u,
          rho_t = result$cell$rho_t,
          method = c("LM", "Difference-in-means estimator"),
          RMSE = c(
            method_row(result, "lm")$average_arm_rmse,
            method_row(result, "dm")$average_arm_rmse
          ),
          stringsAsFactors = FALSE
        )
      })
    )
  })
)
plot_rows$method <- factor(
  plot_rows$method,
  levels = c("LM", "Difference-in-means estimator")
)
plot_rows$rho_u_label <- factor(
  plot_rows$rho_u,
  levels = plot_rho_u,
  labels = paste0("rho[u] == ", plot_rho_u)
)
minima <- do.call(
  rbind,
  lapply(
    split(plot_rows, list(plot_rows$rho_u_label, plot_rows$method)),
    function(group) {
      group[which.min(group$RMSE), c("rho_u_label", "method", "rho_t"), drop = FALSE]
    }
  )
)

plot <- ggplot2::ggplot(
  plot_rows,
  ggplot2::aes(x = rho_t, y = RMSE, colour = method, shape = method)
) +
  ggplot2::geom_point(size = 2.2) +
  ggplot2::facet_wrap(~rho_u_label, labeller = ggplot2::label_parsed) +
  ggplot2::geom_vline(
    data = minima,
    ggplot2::aes(xintercept = rho_t, colour = method, linetype = method),
    linewidth = 0.45,
    show.legend = FALSE
  ) +
  ggplot2::scale_colour_manual(name = NULL, values = c(
    "LM" = "grey15",
    "Difference-in-means estimator" = "grey60"
  )) +
  ggplot2::scale_shape_manual(name = NULL, values = c(
    "LM" = 16,
    "Difference-in-means estimator" = 17
  )) +
  ggplot2::scale_linetype_manual(values = c(
    "LM" = "dashed",
    "Difference-in-means estimator" = "dotted"
  ), guide = "none") +
  ggplot2::theme_minimal(base_size = 11) +
  ggplot2::theme(
    legend.position = "bottom",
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

ggplot2::ggsave(
  "../paper/figures/homog03.pdf",
  plot = plot,
  device = grDevices::cairo_pdf,
  width = 7,
  height = 4,
  bg = "white"
)
