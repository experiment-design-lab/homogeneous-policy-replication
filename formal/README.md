# Lean companion

Machine-checked proofs for part of “Designing Multi-Arm Experiments for Global Average Treatment Effects under Partial Interference.”
This companion runs independently of the R code, manuscript, and application data.

## Reproduce the checks

Install Git, Bash, Python 3.9 or newer, and [Lean/Elan](https://lean-lang.org/install/).
Elan selects the compiler pinned in `lean-toolchain`.
The first setup needs internet access and several gigabytes of disk space.

From the repository root:

```sh
bash formal/scripts/setup
python3 formal/scripts/check.py
```

From inside `formal/`, use `bash scripts/setup` and `python3 scripts/check.py`.
Lean and Mathlib are pinned to `v4.36.0`, and `lake-manifest.json` locks every dependency commit.
Setup uses those commits without updating the lockfile.

A successful run exits with status zero and prints:

```text
Verified 111 main results; only standard logical axioms occur.
```

[checks/verification.json](checks/verification.json) records the compiler version, dependency revisions, axiom audit, and source hashes.
The checker treats build warnings as errors, requires an audit entry for every theorem in the companion, and accepts only `propext`, `Classical.choice`, and `Quot.sound` as transitive axiom dependencies.
It also checks dependency revisions and tracked files against the lockfile, and fails if the lockfile changes during verification.
It rejects changes to source files during a verification run.
It also checks the public concrete Dirichlet theorem types to ensure they carry no normalization-certificate hypothesis.
A failed run replaces the previous success report; an interrupted run leaves a running status.

## Mathematical scope

The checked results cover:

- Unbiasedness of pooled difference in means for the population GATE under uniform shuffling of fixed arm slots, equal cluster sizes, integrable arm means, and identical cluster-contrast laws.
- Fixed arm counts, inclusion probabilities, positive estimator denominators, and the equivalence of unit pooling and cluster averaging in that design.
- Exposure moments derived from categorical assignment masses, including exact finite-library moments for arbitrary deployment weights.
- The DM probability limit from the cluster strong law and the linear mean model, including the effect of conditioning on nonempty arms.
- The Dirichlet normalizing integral for coordinate simplex volume, posterior moments, exposure moments, and bias substitution.

The generic Dirichlet lemmas accept a normalization certificate for reuse with different measure representations.
The concrete-law corollaries supply that certificate from proved Beta-integral and measure-transport theorems.
Their hypotheses require finite nonempty arm and unit sets and positive shape parameters; no unproved normalization identity is supplied.
The [written calculations](DERIVATIONS.md) explain both the mathematical argument and its Lean implementation.
See [PROOF_MAP.md](PROOF_MAP.md) for the manuscript correspondence and remaining formal obligations.

## Files

| File | Contents |
|---|---|
| [Basic.lean](HomogeneousPolicy/Basic.lean) | Potential outcomes, estimands, estimators, and equal-size weighting identities. |
| [FiniteExpectation.lean](HomogeneousPolicy/FiniteExpectation.lean) | Finite averages and uniform-permutation marginals. |
| [CompleteRandomization.lean](HomogeneousPolicy/CompleteRandomization.lean) | Fixed counts, positive denominators, and conditional unbiasedness. |
| [BiasAlgebra.lean](HomogeneousPolicy/BiasAlgebra.lean) | Intercept cancellation and balanced bias algebra. |
| [Superpopulation.lean](HomogeneousPolicy/Superpopulation.lean) | Integrability and the population expectation in Proposition 1. |
| [ExposureMoments.lean](HomogeneousPolicy/ExposureMoments.lean) | Categorical mixtures, focal-unit contributions, and finite-library moments. |
| [DirichletMoments.lean](HomogeneousPolicy/DirichletMoments.lean) | Density tilting, Gamma ratios, and exposure-to-bias substitution given the normalizing integral. |
| [SimplexNormalization.lean](HomogeneousPolicy/SimplexNormalization.lean) | Normalization by successive Beta integrals and the reference volume `1/n!`. |
| [SimplexCoordinates.lean](HomogeneousPolicy/SimplexCoordinates.lean) | Transport to coordinate Lebesgue measure and the coordinate simplex integral. |
| [ConcreteDirichlet.lean](HomogeneousPolicy/ConcreteDirichlet.lean) | Concrete assignment-law, posterior, exposure, and bias results with normalization discharged. |
| [RatioLimit.lean](HomogeneousPolicy/RatioLimit.lean) | Strong laws, convergence in probability, empty arms, and conditioning. |
| [LinearMean.lean](HomogeneousPolicy/LinearMean.lean) | Selected residual restrictions, expected arm totals, and the linear-model DM limit. |
| [AxiomAudit.lean](HomogeneousPolicy/AxiomAudit.lean) | Transitive axiom dependencies of all 111 theorems. |
| [NormalizationAudit.lean](HomogeneousPolicy/NormalizationAudit.lean) | Checks the concrete Dirichlet theorem types for normalization hypotheses. |
| [scripts/check.py](scripts/check.py) | Build, dependency checks, audit, and verification report. |
| [scripts/test_check.py](scripts/test_check.py) | Tests of audit parsing and failure reporting. |
| [scripts/test_moments.py](scripts/test_moments.py) | Exact rational enumeration checks for Dirichlet and finite-library formulas. |

## Development

To run the build alone and the Python regression and enumeration tests, respectively, use:

```sh
bash formal/scripts/lake build
python3 -m unittest discover -s formal/scripts -p 'test_*.py'
```

The `scripts/lake` wrapper uses `lake` on `PATH`, with an optional local compiler in `.toolchain/` taking precedence.
It keeps the Mathlib cache inside this directory.
Git excludes compilers, downloaded dependencies, caches, build files, Python bytecode, and logs.
[checks/environment.json](checks/environment.json) records compiler provenance for the original macOS ARM64 run.

When moving the companion to another repository, copy the source files, scripts, documentation, `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` together.
