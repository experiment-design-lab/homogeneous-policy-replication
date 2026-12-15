# Designing Multi-Arm Experiments for Global Average Treatment Effects under Partial Interference

Public replication materials for the paper by Molly Offer-Westort and Drew Dimmery.
This repository reproduces the simulation analysis and illustrative assignment-regime figure, and includes the Lean companion.

## Scope and data availability

All distributed data are synthetic simulation summaries.
No Facebook-derived data files are included, including aggregate estimates, session-count distributions, bootstrap outputs, or application records.
The Facebook application analysis and Figure 2 cannot be regenerated from the public materials.
No application data are needed for the commands below.

## Setup

Use R 4.4.2 to match the recorded production environment, and Python 3.9 or newer for the release checks and optional Lean checker.
The R packages and their versions are recorded in `renv.lock`.
From the repository root, install renv if needed and restore the project library:

```sh
Rscript --vanilla -e 'install.packages("renv", repos="https://cloud.r-project.org")'
Rscript --vanilla scripts/setup.R
```

Package restoration needs internet access on the first run and may require compiler tools and system libraries for source packages.
The setup script restores into a project-local library.
The runner checks every locked package version and explicitly selects that library for its child R processes.
It does not rely on packages installed in a user's ordinary R library or on automatic project activation.

## Reproduce the figures and tables

```sh
Rscript --vanilla scripts/run.R render
python3 scripts/check_outputs.py
```

This produces Figure 1 (`paper/figures/target_rho.png`), Figure 3 (`paper/figures/homog03.pdf`), and both simulation tables under `paper/tables/`.
The numerical check compares the table files with checksums of the manuscript's simulation tables.
The `paper/` directory holds generated outputs and a short guide; the manuscript and its application figures are not distributed here.
PDF and PNG bytes may vary across graphics devices, fonts, and operating systems.

## Smoke test and simulation reruns

```sh
Rscript --vanilla scripts/run.R smoke
```

The smoke test uses 12 design cells with 12 replications each and two workers by default.
Its checkpoints and outputs are written to an R temporary directory and do not replace distributed inputs or manuscript outputs.
Use `--iterations=24` or `--workers=1` to change those smoke-test settings.

The distributed bundle already contains all 340 production cells with 1,000 replications per cell.
To run a new 340,000-replication study and render its results:

```sh
Rscript --vanilla scripts/run.R simulate --workers=4
Rscript --vanilla scripts/run.R render --bundle=../output/homogeneous_sims_rerun.rds
```

The default rerun checkpoint is `output/homogeneous_sims_rerun.rds`.
Resume an interrupted run with `Rscript --vanilla scripts/run.R resume --workers=4` and the same options.
Checkpoint resumption requires unchanged simulation configuration, scientific source, R runtime, and package versions.
The checksum comparison in `check_outputs.py` applies to outputs rendered from the distributed bundle, rather than an independently simulated bundle with Monte Carlo variation.

The simulation uses deterministic cell-specific seeds and records its configuration, runtime, package versions, and diagnostics.
The production run needed no assignment redraws or linear-model fallback estimates.
The paper's suggestion to use common random numbers is prospective; the distributed production simulation uses separate cell seeds.
The renderer accepts the recorded production source hash and the documented presentation and bundle-filename revision without changing simulation summaries.
The exact pair of permitted hashes is checked in `code/render_homogeneous_outputs.R`.

## Lean companion

```sh
bash formal/scripts/setup
python3 formal/scripts/check.py
python3 -m unittest discover -s formal/scripts -p 'test_*.py'
```

Lean and Mathlib are pinned to version 4.36.0 and the dependency lockfile.
Initial setup requires Lean/Elan, Git, Bash, internet access, and several gigabytes of disk space.
The companion checks 111 theorems and audits their axiom dependencies.
Its [README](formal/README.md), [proof map](formal/PROOF_MAP.md), and [derivations](formal/DERIVATIONS.md) describe the exact scope and remaining formal obligations.
It runs independently of the R analysis and application data.

## Release contents

`PUBLIC_FILES.txt` lists the files intended for version control.
The root ignore rules allow only those paths, so new inputs and generated files are excluded by default.
`release-manifest.json` records source and synthetic-input checksums.
Run `python3 scripts/check_release.py` before committing a release.
This repository has independent Git history and contains no history from the private reference repository.
