# Simulation data

`homogeneous_sims.rds` supplies Figure 3 and the simulation tables.
It contains synthetic results for 340 design cells with 1,000 replications per cell, together with the configuration, deterministic seeds, runtime metadata, summaries, and diagnostics.
The data-generating process is specified in `code/homogeneous_sim.R`.

Run `Rscript --vanilla scripts/run.R render` from the repository root to generate the figures and tables.
Run `Rscript --vanilla scripts/run.R simulate --workers=4` to create a new simulation bundle under `output/`.
