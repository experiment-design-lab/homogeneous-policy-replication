#!/usr/bin/env Rscript

# Reproduce the publication figure from aggregate estimates.

if (basename(normalizePath(getwd())) != "code") {
  stop(
    "Run make_stall_count_effects.R with the repository's code/ directory ",
    "as the working directory."
  )
}

suppressPackageStartupMessages(library(ggplot2))

input_file <- file.path("..", "data", "stall_count_effects.csv")
output_file <- file.path("..", "paper", "figures", "stall_count_effects.pdf")

effects <- read.csv(input_file, stringsAsFactors = FALSE, check.names = FALSE)
required_columns <- c(
  "configuration", "randomization_label", "data_usage", "estimate", "se",
  "interval_lower", "interval_upper"
)
if (!identical(names(effects), required_columns)) {
  stop("Unexpected columns in ", input_file)
}
if (nrow(effects) != 20L ||
    !setequal(effects$configuration, 1:10) ||
    !setequal(effects$randomization_label, c("User", "Video"))) {
  stop("The figure data must contain User and Video estimates for configurations 1--10.")
}
if (!all(table(effects$configuration, effects$randomization_label) == 1L) ||
    !all(effects$data_usage == ifelse(effects$configuration <= 5L, "Low", "High")) ||
    any(!is.finite(effects$estimate)) ||
    any(!is.finite(effects$se) | effects$se <= 0) ||
    !isTRUE(all.equal(effects$interval_lower, effects$estimate - 1.96 * effects$se)) ||
    !isTRUE(all.equal(effects$interval_upper, effects$estimate + 1.96 * effects$se))) {
  stop("The figure data fail an internal label or confidence-interval check.")
}

effects$configuration <- factor(effects$configuration, levels = 1:10)
effects$randomization_label <- factor(
  effects$randomization_label,
  levels = c("User", "Video")
)

position <- position_dodge(width = 0.5)

figure <- ggplot(
  effects,
  aes(
    x = configuration,
    y = estimate,
    ymin = interval_lower,
    ymax = interval_upper,
    colour = randomization_label,
    shape = randomization_label,
    group = randomization_label
  )
) +
  geom_hline(yintercept = 0, colour = "grey45", linewidth = 0.35) +
  geom_linerange(position = position, linewidth = 0.5) +
  geom_point(position = position, size = 2.7) +
  scale_colour_manual(
    name = NULL,
    values = c("User" = "grey15", "Video" = "grey60")
  ) +
  scale_shape_manual(
    name = NULL,
    values = c("User" = 16, "Video" = 17)
  ) +
  scale_x_discrete(name = "Configuration", drop = FALSE) +
  scale_y_continuous(
    name = "Stall change relative to control",
    breaks = seq(-0.06, 0.06, by = 0.03),
    minor_breaks = NULL,
    labels = function(x) sprintf("%.1f%%", 100 * x),
    limits = c(-0.06, 0.06),
    expand = expansion(mult = c(0, 0))
  ) +
  theme_minimal(base_size = 11) +
  theme(
    panel.grid.major = element_line(colour = "grey90", linewidth = 0.4),
    panel.grid.minor = element_blank(),
    panel.border = element_rect(colour = "grey55", fill = NA, linewidth = 0.4),
    axis.title = element_text(colour = "black"),
    axis.text = element_text(colour = "grey25"),
    legend.position = "bottom",
    legend.direction = "horizontal"
  )

dir.create(dirname(output_file), recursive = TRUE, showWarnings = FALSE)
ggsave(
  filename = output_file,
  plot = figure,
  device = grDevices::cairo_pdf,
  width = 7,
  height = 4,
  units = "in",
  bg = "white"
)
