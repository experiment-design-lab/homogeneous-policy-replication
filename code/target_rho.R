if (basename(normalizePath(getwd())) != "code" ||
    !file.exists(file.path("..", "renv.lock"))) {
  stop("Run target_rho.R with the repository's code/ directory as the working directory.")
}

suppressPackageStartupMessages({
  library(dplyr)
  library(ggplot2)
  library(grid)
  library(patchwork)
})

# Data helper
make_data <- function(label, proportions_list) {
  do.call(rbind, lapply(seq_along(proportions_list), function(i) {
    data.frame(
      group = paste0("g", i),
      comp = c("A", "B", "C"),
      prop = proportions_list[[i]],
      label = label
    )
  }))
}

# Proportions for each column
data_1    <- make_data("clusterUniform", list(c(1,0,0), c(0,1,0), c(0,0,1)))
data_star <- make_data(
  "intermediate",
  list(c(4/6,1/6,1/6), c(1/6,4/6,1/6), c(1/6,1/6,4/6))
)
data_balanced <- make_data(
  "fixedBalanced",
  rep(list(rep(1 / 3, 3)), 3)
)

all_data <- bind_rows(data_1, data_star, data_balanced)
all_data$comp <- factor(all_data$comp, levels = c("C", "B", "A"))
all_data$label <- factor(
  all_data$label,
  levels = c("clusterUniform", "intermediate", "fixedBalanced")
)

# Greyscale-safe fills: light, medium, dark
fill_colors <- c("A" = "#D9D9D9", "B" = "#969696", "C" = "#525252")

# Bar plot function — coord_fixed for square bars
plot_bar <- function(df, cluster_label = NULL) {
  p <- ggplot(df, aes(x = 1, y = prop, fill = comp)) +
    geom_bar(stat = "identity", width = 1, colour = "white", linewidth = 0.3) +
    scale_fill_manual(values = fill_colors,
                      labels = c("A" = "Control", "B" = "High-data", "C" = "Low-data"),
                      breaks = c("A", "B", "C"),
                      name = NULL) +
    coord_fixed(ratio = 1) +
    theme_void() +
    theme(legend.position = "none")

  if (!is.null(cluster_label)) {
    p <- p + labs(y = cluster_label) +
      theme(axis.title.y.left = element_text(angle = 0, size = 9, vjust = 0.5,
                                              margin = margin(r = 8)))
  }
  p
}

# Generate 9 plots
plots <- all_data |>
  group_by(label, group) |>
  group_split() |>
  lapply(plot_bar)

# Add cluster labels to leftmost plots only
cluster_names <- c("Cluster 1", "Cluster 2", "Cluster 3")
for (i in 1:3) {
  df_i <- all_data |> filter(label == levels(all_data$label)[1], group == paste0("g", i))
  plots[[i]] <- plot_bar(df_i, cluster_label = cluster_names[i])
}

# Bottom labels
bot1 <- wrap_elements(full = textGrob(
  "cluster-uniform",
  gp = gpar(fontsize = 10)))
bot2 <- wrap_elements(full = textGrob(
  "intermediate",
  gp = gpar(fontsize = 10)))
bot3 <- wrap_elements(full = textGrob(
  "fixed balanced",
  gp = gpar(fontsize = 10)))

# Legend
legend_source <- plots[[5]] + theme(legend.position = "bottom",
                                     legend.direction = "horizontal",
                                     legend.text = element_text(size = 9))
shared_legend <- wrap_elements(
  full = cowplot::get_plot_component(legend_source, "guide-box-bottom"))

# Assemble with / (row stacking)
layout <- (plots[[1]] + plots[[4]] + plots[[7]]) /
  (plots[[2]] + plots[[5]] + plots[[8]]) /
  (plots[[3]] + plots[[6]] + plots[[9]]) /
  (bot1 + bot2 + bot3) /
  shared_legend +
  plot_layout(heights = c(1, 1, 1, 0.25, 0.12))

ggsave(file.path("..", "paper", "figures", "target_rho.png"),
       plot = layout, width = 5.5, height = 5, dpi = 300,
       units = "in", device = "png", bg = "white")
