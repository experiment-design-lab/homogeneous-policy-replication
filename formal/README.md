# Lean companion

Machine-checked proofs for part of “Designing Multi-Arm Experiments for Global Average Treatment Effects under Partial Interference.”
This companion runs independently of the R simulations.

## Build the proofs

Install Git, Bash, and [Lean/Elan](https://lean-lang.org/install/).
Elan selects the compiler pinned in `lean-toolchain`.
The first setup needs internet access and several gigabytes of disk space.

From the repository root:

```sh
bash formal/scripts/setup
bash formal/scripts/lake build
```

From inside `formal/`, use `bash scripts/setup` and `bash scripts/lake build`.
Lean and Mathlib are pinned to `v4.36.0`, and `lake-manifest.json` locks every dependency commit.
Setup uses those commits without updating the lockfile.

A successful build type-checks all 111 theorems.
The project treats Lean warnings as errors.

## Mathematical scope

The checked results cover:

- Unbiasedness of the pooled difference-in-means estimator for the population GATE under uniform shuffling of fixed arm slots, equal cluster sizes, integrable arm means, and identical cluster-contrast laws.
- Fixed arm counts, inclusion probabilities, positive estimator denominators, and the equivalence of unit pooling and cluster averaging in that design.
- Exposure moments derived from categorical assignment masses, including exact finite-library moments for arbitrary deployment weights.
- The DM probability limit from the cluster strong law and the linear mean model, including the effect of conditioning on nonempty arms.
- The Dirichlet normalizing integral for coordinate simplex volume, posterior moments, exposure moments, and bias substitution.

The generic Dirichlet lemmas accept a normalization certificate for reuse with different measure representations.
The concrete-law corollaries supply that certificate from proved Beta-integral and measure-transport theorems.
The concrete results require finite nonempty arm and unit sets and positive shape parameters.
The [written calculations](DERIVATIONS.md) explain both the mathematical argument and its Lean implementation.
See [PROOF_MAP.md](PROOF_MAP.md) for the manuscript correspondence and mathematical scope.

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
