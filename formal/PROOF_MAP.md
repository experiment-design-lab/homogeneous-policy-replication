# Manuscript-to-Lean proof map

The companion covers Proposition 1, the conditional moments in Proposition 2, and the probability limit and bias in Section 5.3.
See the [build instructions](README.md) to run the proofs and the [derivations](DERIVATIONS.md) for the calculations in the paper's notation.

## Notation

| Paper | Lean |
|---|---|
| Clusters $j=1,\ldots,J$ and units $i=1,\ldots,N$ | `C` and `U` are finite types with $J$ and $N$ elements. |
| Arms $0,\ldots,M$ | `Arm` includes control, while `I` indexes the $M$ noncontrol arms in the bias calculation. |
| Assignment $\mathbf A$ and cluster assignment $\mathbf A_j$ | `Assignment C U Arm` is `C → U → Arm`, with `A j i` giving $A_{j,i}$. |
| $Y_{j,i}(\mathbf A_j)$ | `observedOutcome` evaluates the local `PotentialOutcomes` schedule at the realized assignment. |
| Uniform policy $\bar{\mathbf m}_j$ | `uniformPotential` evaluates the schedule at `fun _ => m`. |
| $J_a$ in Appendix C.1 | `armCount template a` counts clusters assigned to arm $a$. |
| $N_{j,a}$ and $U_{j,a}$ in Appendix C.3 | `countTotal` counts units assigned to $a$ in cluster $j$ and `outcomeTotal` sums their observed outcomes. |
| $p_{j[\ell]}(\mathbf A_j)$ | `realizedShare` counts the focal unit in the share for its assigned arm and divides by $N_j$. |
| $q_{a\ell}=E[p_{j[\ell]}(\mathbf A_j)\mid A_{j,i}=a]$ | `conditionalExposure` computes the conditional share from assignment probabilities. |

In [Basic.lean](HomogeneousPolicy/Basic.lean), partial interference is built into the domain of the potential outcomes.
`partial_interference` gives Equation (1) when two assignments agree in cluster $j$.
A common unit type imposes equal sizes across clusters, while a calculation for a single cluster can use any $N_j>0$.

## Proposition 1 and Appendix C.1

Lean represents the difference-in-means estimator in (4) in two ways.
For cluster-uniform assignment, `unitDM` uses one arm per cluster, so `T j` is the common value of $A_{j,i}$ for every $i$.
For assignments that vary within a cluster, `pooledDM` uses the two ratios of observed totals described below.

[CompleteRandomization.lean](HomogeneousPolicy/CompleteRandomization.lean) assigns clusters by uniformly permuting a template with fixed arm counts.
For a fixed sample of potential outcomes, `complete_randomization_unitDM_unbiased_pooled` proves Equation (S2).

```lean
average (fun σ : Equiv.Perm C =>
  unitDM Y (shuffled template σ) m control)
    = pooledGate Y m control
```

| Result | Role in the proof |
|---|---|
| `selected_observation` | Uses consistency to write the selected outcome as the uniform-policy potential outcome. |
| `unitArmMean_eq_clusterArmMean` | Writes each pooled unit mean as an average of cluster means for equal cluster sizes. |
| `shuffled_armCount` and `shuffled_unit_denominator_pos` | Fix the counts and establish positive denominators $NJ_m$ and $NJ_0$ when $J_m,J_0>0$. |
| `average_perm_apply` and `shuffled_marginal` | Derive each cluster's probability $J_a/J$ of receiving arm $a$. |
| `complete_randomization_armMean_unbiased` | Takes the design expectation of each arm mean. |
| `sampleGate_eq_pooledGate` | Equates the average of cluster contrasts to the unit average in (S2). |

The shuffle is independent of the sampled potential outcomes.
Each labeled assignment with the specified counts corresponds to $\prod_a J_a!$ permutations of the slots.
This counting observation explains the equivalence to complete cluster randomization.
The Lean proof works directly with the shuffle.

[Superpopulation.lean](HomogeneousPolicy/Superpopulation.lean) takes the expectation over cluster sampling.
`complete_randomization_population_unbiased` assumes integrable cluster means under both uniform policies and identically distributed cluster contrasts.
The paper's i.i.d. cluster sampling gives the common distribution.
`complete_randomization_population_unit_gate_unbiased` assumes finite first moments for the unit potential outcomes under both policies and gives the unit-weighted population GATE in Equation (3).

## Proposition 2 and Appendix C.2

[ExposureMoments.lean](HomogeneousPolicy/ExposureMoments.lean) derives arm probabilities and distinct-unit joint probabilities from independent categorical draws conditional on $\boldsymbol{\Pi}_j$.
`conditionalExposure_from_pair_masses` separates the focal unit's contribution from those of the other $N_j-1$ units.
`mixture_conditional_exposure` gives the result for a general mixing law.
For the finite library in Section 5.1, `library_conditional_exposure` derives the exposure moment in Appendix B from the vectors $\boldsymbol{\pi}^{(k)}$ and their deployment probabilities, assuming a positive marginal probability for the focal arm.

[DirichletMoments.lean](HomogeneousPolicy/DirichletMoments.lean) derives the posterior mean by updating the density and taking the ratio of normalizing integrals.
The generic lemmas use `HasDirichletNormalization`.
[SimplexNormalization.lean](HomogeneousPolicy/SimplexNormalization.lean) proves the integral by successive Beta integrations.
[SimplexCoordinates.lean](HomogeneousPolicy/SimplexCoordinates.lean) identifies the reference measure with Lebesgue measure on the open coordinate simplex.

[ConcreteDirichlet.lean](HomogeneousPolicy/ConcreteDirichlet.lean) supplies this proof for any finite nonempty arm set.
The assignment probabilities are nonnegative and sum to one.
The following results require positive shapes and carry no normalization assumption.

| Result | Paper |
|---|---|
| `concrete_dirichlet_posterior_mean` | Equation (17) with all shapes set to $\bar\alpha$. |
| `concrete_dirichlet_conditional_exposure` | Expected realized share for arbitrary positive shapes, including $\kappa w_a$ in (16). |
| `concrete_balanced_dirichlet_exposure` | Equation (18) under the symmetric design in (14). |
| `concrete_dirichlet_exposure_bias` | Equation (20) after substituting (18) into (19) and subtracting (11). |

## Section 5.3 and Appendix C.3

[LinearMean.lean](HomogeneousPolicy/LinearMean.lean) uses Equation (10) with $c$ absorbed into $\boldsymbol{\delta}$.
For each arm, the inputs are a common positive marginal probability $r_a$, the moments $E[\mathbf{1}\{A_{j,i}=a\}p_{j[\ell]}(\mathbf A_j)]=r_a q_{a\ell}$, and $E[\mathbf{1}\{A_{j,i}=a\}\varepsilon_{j,i}]=0$.
Within-cluster exchangeability of assignment and the paper's conditional mean assumption supply these restrictions.
The assignment-moment and probability-limit proofs are separate.

| Result | Role in the proof |
|---|---|
| `linear_selected_integral` | Integrates the outcome multiplied by the arm indicator. |
| `linear_arm_total_ratio` | Sums over units and cancels the factor $Nr_a$ in the ratio of expected totals. |
| `pooledArmRatio_strong_law` | Establishes almost-sure convergence for each arm with integrable totals, pairwise independent and identically distributed cluster states, and a positive mean count. |
| `linear_pooledDM_probability_limit` | Subtracts the control limit and gives convergence in probability to (19). |
| `empty_arm_probability_tendsto_zero` | Shows that the probability of an empty arm vanishes for each arm. |
| `conditioned_failure_probability_tendsto_zero` | Bounds the probability of an estimation error conditional on an event whose probability tends to one. |

[RatioLimit.lean](HomogeneousPolicy/RatioLimit.lean) treats the cluster as the sampling unit and allows dependence between its outcome total and count.
For the redraw rule in Appendix B, a finite union bound connects the last two results.
The moments in (17)–(20) use the original assignment law $D$.
Conditioning on $\mathbf A\in\mathcal V$ preserves the probability limit but can change finite-sample moments.

[BiasAlgebra.lean](HomogeneousPolicy/BiasAlgebra.lean) defines `linearGate` as $(\beta_m+\delta_{m,m})-\beta_0$ in (11).
In the concrete bias theorem, `none` represents control and `some m` represents a noncontrol arm.
`intercepts_cancel` removes the intercepts, and `balanced_bias_formula` factors the difference using $\rho_T(\bar\alpha)$ from (15).
Equation (20) gives the probability-limit bias used to approximate finite-sample bias in Section 5.4.

## Scope

The [derivations](DERIVATIONS.md) also give the correlation calculation, the limiting values of the expected share in (18), and the finite union bound.
These calculations are outside the companion build.
The EATE in (2), the covariance model, OLS estimability, unequal-size tuning, RMSE optimization, and the numerical simulations are outside the formalization.
