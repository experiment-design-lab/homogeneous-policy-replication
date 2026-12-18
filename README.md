# Designing Multi-Arm Experiments for Global Average Treatment Effects under Partial Interference

Replication materials for the paper by Molly Offer-Westort and Drew Dimmery.
This repository reproduces Figures 1–3 and the simulation tables and includes the Lean companion.
Figure 2 uses [aggregate estimates](data/README.md) from the user-level and user–video randomized experiments.
The underlying Facebook data are proprietary.
The files needed to reproduce the rest of the application analysis are unavailable.

## Setup

Use R 4.4.2 with Cairo graphics support for the Figure 2 PDF.
From the repository root, install renv if needed and restore the packages listed in `renv.lock`.

```sh
Rscript --vanilla -e 'if (!requireNamespace("renv", quietly=TRUE)) install.packages("renv", repos="https://cloud.r-project.org")'
Rscript --vanilla scripts/setup.R
```

Setup installs the pinned packages into a project-local library, which the replication commands use automatically.
The first setup requires internet access.
Installing source packages may also require compiler tools and system libraries.

## Reproduce the figures and tables

The generated figures and tables are included under `paper/`.
Run the following command from the repository root to regenerate them.

```sh
Rscript --vanilla scripts/run.R render
```

The render command reads `data/stall_count_effects.csv` for Figure 2 and `data/homogeneous_sims.rds` for Figure 3 and the simulation tables.

| Paper output | File |
|---|---|
| Figure 1 — Assignment regimes | [paper/figures/target_rho.png](paper/figures/target_rho.png) |
| Figure 2 — Stall-count effects relative to control | [paper/figures/stall_count_effects.pdf](paper/figures/stall_count_effects.pdf) |
| Figure 3 — Simulation RMSE | [paper/figures/homog03.pdf](paper/figures/homog03.pdf) |
| Simulation results at each estimator's minimum-RMSE design | [paper/tables/homogeneous_sim_results_summary.tex](paper/tables/homogeneous_sim_results_summary.tex) |
| Selected simulation results | [paper/tables/homogeneous_sim_results.tex](paper/tables/homogeneous_sim_results.tex) |

## Run the simulations

To run the full 340-cell study with 1,000 replications per cell and render its results:

```sh
Rscript --vanilla scripts/run.R simulate --workers=4
Rscript --vanilla scripts/run.R render --bundle=../output/homogeneous_sims_rerun.rds
```

The simulation checkpoint is `output/homogeneous_sims_rerun.rds`.
Resume an interrupted run with:

```sh
Rscript --vanilla scripts/run.R resume --workers=4
```

Use the same configuration, source files, R version, and package versions when resuming.
Each design cell has a deterministic seed.
The saved bundle contains the configuration, seeds, runtime metadata, summaries, and diagnostics.

## Verify the Lean proofs

Install Git, Bash, and [Lean/Elan](https://lean-lang.org/install/), then run:

```sh
bash formal/scripts/setup
bash formal/scripts/lake build
```

Lean and Mathlib are pinned to version 4.36.0.
The build type-checks all 111 theorems.
See the [Lean README](formal/README.md) for verification details, the [proof map](formal/PROOF_MAP.md) for the manuscript correspondence, and the [derivations](formal/DERIVATIONS.md) for the mathematical arguments.
