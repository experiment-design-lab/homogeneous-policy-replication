# Manuscript-to-Lean proof map

This document maps the checked statements to the manuscript and identifies the remaining proof obligations.
For setup and verification commands, see [README.md](README.md).
The [written derivations](DERIVATIONS.md) give the calculations and explain the normalization proof.

## Notation and assumptions

| Manuscript | Lean representation |
|---|---|
| Clusters $j=1,\ldots,J$ | Finite type `C`, for example `Fin J`. |
| Units $i=1,\ldots,N$ in each cluster | Common finite type `U`, for example `Fin N`. |
| Arms $0,\ldots,M$ | Type `Arm`, for example `Fin (M + 1)`; control is an explicit parameter. |
| Within-cluster assignment | `U → Arm`. |
| Full assignment | `Assignment C U Arm`, or `C → U → Arm`. |
| Local potential outcomes | `PotentialOutcomes C U Arm`, or `C → U → (U → Arm) → ℝ`. |
| Observed outcomes | `observedOutcome`; `uniformObserved` under cluster-uniform assignment. |
| Uniform-policy cluster mean | `clusterMean`. |
| Sample GATE | `pooledGate`, equal to `sampleGate` under equal cluster sizes. |
| Pooled difference in means | `unitDM`. |
| Design expectation | `average` over the finite permutation type. |

The local assignment input encodes partial interference as a model restriction.
`partial_interference` checks its consequence for observed outcomes by substitution.
The common unit type `U` imposes equal cluster sizes.
The sample GATE conditions on the potential-outcome schedule; it is distinct from the paper's population GATE.

## Proposition 1: conditional finite-sample result

[CompleteRandomization.lean](HomogeneousPolicy/CompleteRandomization.lean) proves:

```lean
average (fun σ : Equiv.Perm C =>
  unitDM Y (shuffled template σ) m control)
    = pooledGate Y m control
```

The theorem `complete_randomization_unitDM_unbiased_pooled` requires finite nonempty cluster and unit types, decidable equality for clusters and arms, and positive template counts for the selected treatment and control arms.
The potential-outcome schedule `Y` is arbitrary and fixed.
The assignment law is uniform over permutations of a fixed allocation template, with `shuffled template σ j = template (σ j)`.
Cluster assignments under this law are dependent.

The proof uses the following results:

| Result | Role |
|---|---|
| `sampleGate_eq_pooledGate` | Equates cluster and unit weighting for equal cluster sizes. |
| `selected_observation` | Applies consistency within the selected arm. |
| `unitArmMean_eq_clusterArmMean` | Rewrites the pooled estimator as a cluster-average ratio. |
| `average_perm_apply` | Derives the uniform-permutation marginal using a swap bijection. |
| `shuffled_armCount` | Establishes fixed arm counts under every shuffle. |
| `shuffled_marginal` | Derives each cluster's inclusion probability $J_a/J$. |
| `complete_randomization_armMean_unbiased` | Combines fixed denominators and inclusion probabilities. |
| `complete_randomization_unitDM_unbiased_pooled` | Gives unbiasedness for the unit-weighted sample GATE. |

Separately, `shuffled_unit_denominator_pos` proves that the pooled unit denominator is positive under the theorem's assumptions.
This matters because Lean defines division at zero for all real inputs.
The final unbiasedness theorem assumes neither inclusion probabilities nor the desired expectation identity.
It corresponds to the conditional design-expectation step in Appendix C.1.

`complete_randomization_population_unbiased` in [Superpopulation.lean](HomogeneousPolicy/Superpopulation.lean) now integrates the fixed-sample identity over the sampling law.
It requires integrability of the treatment and control cluster means and identical distributions for cluster contrasts.
It derives integrability of the estimator under every shuffle before interchanging the design average and sampling integral.
The resulting `populationGate` is the expected contrast in a sampled cluster, with equal cluster sizes supplying unit weighting.
`complete_randomization_population_unit_gate_unbiased` also states the result directly as the uniform-unit average of expected potential-outcome contrasts, deriving cluster-mean integrability from unit first moments.

Equivalence of the shuffle law to uniform sampling over labeled fixed-count assignment vectors remains a separate counting obligation.
The unbiasedness results hold directly for the uniform-shuffle law.
No unequal-cluster-size ratio-estimator unbiasedness is asserted.

## Exposure moments and the explicit bias

[BiasAlgebra.lean](HomogeneousPolicy/BiasAlgebra.lean) proves three identities:

1. `intercepts_cancel` subtracts the model-implied GATE from the exposure-mean contrast and cancels the arm intercepts.
2. `momentBias_from_balanced_moments` substitutes the supplied balanced moment functions and factors the sums.
3. `balanced_bias_formula` substitutes $h=1/N+(N-1)\rho_T/N$ and $w=1/(M+1)$ to obtain the displayed bias formula (`eq:dm-bias`).

The finite type `I` indexes the non-control arms, so `Fintype.card I + 1` is the total number of arms.
The selected treatment's exposure slopes and the control exposure slopes are separate inputs.
The algebraic theorem requires $N>0$; it does not require probability bounds on $\rho_T$ because it asserts an identity in real numbers.

[ExposureMoments.lean](HomogeneousPolicy/ExposureMoments.lean) derives the arm marginals and distinct-unit joint masses from product categorical assignment masses.
`conditionalExposure_from_pair_masses` separates the focal unit from the other units.
`mixture_conditional_exposure` expresses the result using first and second moments of a general probability-vector mixing law.
`library_conditional_exposure` specializes it to actual library vectors and deployment weights.
The finite-library assignment law is also proved nonnegative and normalized under the usual probability-vector and weight conditions.

[DirichletMoments.lean](HomogeneousPolicy/DirichletMoments.lean) defines the Dirichlet density kernel, its Gamma normalizer, and the induced finite assignment masses.
`dirichletKernel_tilt` and `dirichletNormalizer_observation_ratio` derive the density update and normalizer ratio.
`dirichlet_posterior_mean` then derives the conditional vector mean.
`balanced_dirichlet_exposure_from_normalization` derives Proposition 2's balanced exposure formula, with assignment-density integrability proved from simplex bounds.
`dirichlet_exposure_bias_from_normalization` connects these derived exposures to the displayed bias formula (`eq:dm-bias`).

`HasDirichletNormalization` is the generic interface stating that the simplex kernel integral equals its Gamma normalizer for positive shapes.
It is now discharged for a concrete reference measure:

1. [SimplexNormalization.lean](HomogeneousPolicy/SimplexNormalization.lean) constructs a shape-independent stick-breaking chart measure and proves normalization by induction using the real Beta integral.
2. [SimplexCoordinates.lean](HomogeneousPolicy/SimplexCoordinates.lean) proves that its free-coordinate pushforward is Lebesgue measure restricted to the open coordinate simplex.
3. `coordinateSimplex_dirichlet_integral` gives the normalizing integral directly in the paper's coordinates.
4. [ConcreteDirichlet.lean](HomogeneousPolicy/ConcreteDirichlet.lean) reindexes the construction for any finite nonempty arm set and supplies the proved certificate to the moment lemmas.

The concrete results are `concrete_dirichlet_posterior_mean`, `concrete_dirichlet_conditional_exposure`, `concrete_balanced_dirichlet_exposure`, and `concrete_dirichlet_exposure_bias`.
The induced assignment masses are also proved nonnegative and to sum to one.
These results require positive shapes and the stated finite indexing conditions, with no normalization hypothesis.
The theorem-type audit checks that this hypothesis does not reappear in the public concrete-law interface.

## The DM probability limit

[RatioLimit.lean](HomogeneousPolicy/RatioLimit.lean) treats the cluster state as the sampling unit.
The numerator and denominator are separate measurable functions of that same state.

| Result | Role |
|---|---|
| `pooledArmRatio_strong_law` | Derives almost-sure ratio convergence from integrable totals, common cluster laws, pairwise cluster independence, and a positive mean count. |
| `pooledDM_probability_limit` | Subtracts the arm limits and derives convergence in probability. |
| `empty_arm_probability_tendsto_zero` | Shows that empty-arm probability vanishes. |
| `conditioned_failure_probability_tendsto_zero` | Shows that conditioning on events with probability tending to one preserves consistency. |

The manuscript's set $\mathcal V$ contains assignments with positive experiment-wide counts in every required arm.
Its RMSE expectation explicitly conditions on $\mathbf A\in\mathcal V$, while the Dirichlet exposure moments remain under the original assignment law $D$.
In `conditioned_failure_probability_tendsto_zero`, take `G n` to be this nonempty-arm event and `B n` an estimation-error event.
The replay appendix describes this conditional law directly, without introducing a separate mass-function symbol.
The shortened conjugacy proof retains the posterior update, conditional independence, and focal-unit correction; its mathematical claims and the Lean theorem statements and proofs are unchanged.
The companion does not assert exact finite-sample RMSE identities or unchanged exposure moments after this conditioning.

[LinearMean.lean](HomogeneousPolicy/LinearMean.lean) supplies the link to the outcome model.
`linear_selected_integral` derives the selected outcome moment from a zero selected residual moment.
`linear_arm_total_ratio` sums over units and cancels the common positive arm marginal.
`linear_pooledDM_probability_limit` combines these identities with the cluster-law theorem to obtain the displayed probability limit (`eq:dm-expectation`).

Its exposure inputs satisfy $E[\mathbf1\{A_i=a\}p_\ell]=r_a q_{a\ell}$ and $E[\mathbf1\{A_i=a\}]=r_a>0$, common across units.
These restrictions identify the actual conditional exposure moments; no desired estimator limit is supplied as a hypothesis.
The residual restriction follows from the paper's zero conditional mean error assumption.
The theorems establish a probability limit and its model-implied bias, not exact finite-sample DM bias.

## Remaining formal obligations

- Prove the counting equivalence between shuffled slots and uniformly sampled fixed-count assignment vectors.
- Formalize error covariance and LM contrast estimability if those claims are added to the companion's scope.

The formalization checks mathematical consequences of its definitions and assumptions.
It does not verify empirical assumptions, proprietary data, the numerical contents of a historical assignment library, or the Sobol construction that generated it.
