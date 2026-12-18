# Figures and tables

The `figures/` directory contains Figures 1–3, and `tables/` contains both simulation tables.
In [Figure 2](figures/stall_count_effects.pdf), circles show user-level randomization and triangles show user–video randomization.
The [plotting script](../code/make_stall_count_effects.R) reads the [aggregate relative effects](../data/stall_count_effects.csv).
To regenerate them, run `Rscript --vanilla scripts/run.R render` from the repository root.
See the root README for setup and simulation commands.
