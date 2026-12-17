# Lean companion

Machine-checked proofs for part of “Designing Multi-Arm Experiments for Global Average Treatment Effects under Partial Interference.”
This companion runs independently of the R simulations.

## Build the proofs

Install Git, Bash, and [Lean/Elan](https://lean-lang.org/install/).
Elan selects the compiler pinned in `lean-toolchain`.
Setup requires an internet connection and several GB of disk space.

Run these commands from the repository root.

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

- **Proposition 1 and Appendix C.1.**
  Under complete cluster randomization with equal cluster sizes and fixed positive cluster counts for treatment and control, the difference-in-means estimator is design-unbiased for the sample GATE.
  Averaging over sampling gives the population GATE under integrable arm means and identically distributed cluster contrasts.
- **Proposition 2 and Appendix C.2.**
  The proofs derive the Dirichlet normalizing integral, the posterior mean in (17), and the expected realized share in (18).
  A separate result gives the exact conditional exposure moments for a finite library with specified deployment probabilities.
- **Section 5.3 and Appendix C.3.**
  The proofs derive the probability limit in (19) from cluster totals under the linear mean model and the bias in (20) for the symmetric Dirichlet design.
  Section 5.4 uses this bias as a finite-sample approximation.

The [proof map](PROOF_MAP.md) links the equations to Lean declarations and lists their assumptions.
The [derivations](DERIVATIONS.md) give the calculations in the paper's notation.

## Files

| File | Contents |
|---|---|
| [Basic.lean](HomogeneousPolicy/Basic.lean) | Potential outcomes, estimands, estimators, and equal-size weighting identities. |
| [FiniteExpectation.lean](HomogeneousPolicy/FiniteExpectation.lean) | Finite averages and uniform-permutation marginals. |
| [CompleteRandomization.lean](HomogeneousPolicy/CompleteRandomization.lean) | Fixed counts, positive denominators, and conditional unbiasedness. |
| [BiasAlgebra.lean](HomogeneousPolicy/BiasAlgebra.lean) | Intercept cancellation and the bias formula for the symmetric Dirichlet design. |
| [Superpopulation.lean](HomogeneousPolicy/Superpopulation.lean) | Integrability and the population expectation in Proposition 1. |
| [ExposureMoments.lean](HomogeneousPolicy/ExposureMoments.lean) | Categorical mixtures, focal-unit contributions, and finite-library moments. |
| [DirichletMoments.lean](HomogeneousPolicy/DirichletMoments.lean) | Density tilting, Gamma ratios, and exposure-to-bias substitution given the normalizing integral. |
| [SimplexNormalization.lean](HomogeneousPolicy/SimplexNormalization.lean) | Normalization by successive Beta integrals and the reference volume `1/n!`. |
| [SimplexCoordinates.lean](HomogeneousPolicy/SimplexCoordinates.lean) | Transport to coordinate Lebesgue measure and the coordinate simplex integral. |
| [ConcreteDirichlet.lean](HomogeneousPolicy/ConcreteDirichlet.lean) | Concrete assignment-law, posterior, exposure, and bias results with normalization discharged. |
| [RatioLimit.lean](HomogeneousPolicy/RatioLimit.lean) | Strong laws, convergence in probability, empty arms, and conditioning. |
| [LinearMean.lean](HomogeneousPolicy/LinearMean.lean) | Selected residual restrictions, expected arm totals, and the probability limit in (19). |
