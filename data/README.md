# Replication data

## Figure 2

`stall_count_effects.csv` contains 20 aggregate estimates, one for each of ten configurations under each randomization design.
The `randomization_label` column distinguishes user-level assignment (`User`, one arm per user across sessions) from user–video assignment (`Video`, one arm per user–video pair).
The `data_usage` column identifies low-data configurations 1–5 and high-data configurations 6–10.

Each `estimate` is the proportional change in stall count relative to that experiment’s own control.
For example, 0.03 represents a 3% increase.
The `se` column gives the delta-method standard error.
The 95% confidence limits in `interval_lower` and `interval_upper` equal the estimate minus and plus 1.96 standard errors, respectively.

The plotting script uses these summaries directly.
The underlying Facebook observations and the distributions of stalls and session sizes remain proprietary.

## Figure 3 and the simulation tables

`homogeneous_sims.rds` supplies Figure 3 and the simulation tables.
It contains synthetic results for 340 design cells with 1,000 replications per cell, together with the configuration, deterministic seeds, runtime metadata, summaries, and diagnostics.
The data-generating process is specified in `code/homogeneous_sim.R`.

## Regenerate outputs

Run `Rscript --vanilla scripts/run.R render` from the repository root to generate the figures and tables.
Run `Rscript --vanilla scripts/run.R simulate --workers=4` to create a new simulation bundle under `output/`.
