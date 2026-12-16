# Designing Multi-Arm Experiments for Global Average Treatment Effects under Partial Interference

Replication materials for the paper by Molly Offer-Westort and Drew Dimmery.
This repository reproduces Figure 1, Figure 3, and the simulation tables, and provides the Lean companion.
Figure 2 and the application analysis require data that are not included in this repository.

## Setup

Use R 4.4.2.
From the repository root, install renv if needed and restore the packages listed in `renv.lock`:

```sh
Rscript --vanilla -e 'if (!requireNamespace("renv", quietly=TRUE)) install.packages("renv", repos="https://cloud.r-project.org")'
Rscript --vanilla scripts/setup.R
```

Setup installs the pinned packages into a project-local library, which the replication commands use automatically.
The first setup requires internet access; installing source packages may also require compiler tools and system libraries.

## Reproduce the figures and tables

The generated figures and tables are included under `paper/`.
Regenerate them with:

```sh
Rscript --vanilla scripts/run.R render
```

The render command reads `data/homogeneous_sims.rds` and writes:

| Paper output | File |
|---|---|
| Figure 1: assignment regimes | [paper/figures/target_rho.png](paper/figures/target_rho.png) |
| Figure 3: simulation RMSE | [paper/figures/homog03.pdf](paper/figures/homog03.pdf) |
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
Initial setup requires internet access and several gigabytes of disk space.
The build type-checks all 111 theorems.
See the [Lean README](formal/README.md) for verification details, the [proof map](formal/PROOF_MAP.md) for the manuscript correspondence, and the [derivations](formal/DERIVATIONS.md) for the mathematical arguments.
