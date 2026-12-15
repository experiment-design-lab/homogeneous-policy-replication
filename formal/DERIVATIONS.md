# Derivations and verification boundaries

This note records the arguments connecting the formal statements to Propositions 1 and 2 and the DM probability-limit calculation.
The manuscript's experimental design and estimand are unchanged.

| Argument | Verification |
|---|---|
| Population unbiasedness under fixed-count cluster randomization | Checked in Lean under integrability and identical cluster-contrast laws. |
| General categorical-mixture exposure moments | Checked from assignment masses, including the focal unit. |
| Finite-library exposure moments | Checked for arbitrary vectors and deployment weights satisfying the probability-law conditions. |
| Dirichlet normalization, posterior, and exposure moments | Checked for the concrete coordinate simplex reference measure. |
| Linear mean model to the DM probability limit | Checked using cluster totals, zero selected residual moments, and the strong law. |
| Dirichlet exposure moments to the displayed bias | Checked with the proved normalizing integral supplied. |

## Population expectation

For a fixed sample of potential outcomes, complete cluster randomization with fixed positive arm counts gives

\[
E_D[\widehat\Psi_m\mid\mathcal S]
=\frac1J\sum_{j=1}^J\{\overline Y_j(m)-\overline Y_j(0)\}.
\]

Assume that the uniform-policy cluster means entering the estimator are integrable and that the cluster contrasts share a common distribution.
Integrating each summand yields the population mean contrast, so

\[
E_{\mathcal S,D}[\widehat\Psi_m]
=E_{\mathcal S}[\overline Y_{j_0}(m)-\overline Y_{j_0}(0)]
=\Psi_m^{\mathrm{GATE}}.
\]

Equal cluster sizes make the cluster and unit weightings agree.
Neither within-cluster independence nor independence among sampled clusters is needed for this expectation identity.
The manuscript's i.i.d. cluster sampling assumption supplies the common cluster law.
Randomization uses the same uniform shuffle law for every potential-outcome sample.
Integrability permits interchanging the finite design average and the sampling integral.
These steps are checked in `complete_randomization_population_unbiased`.
`populationGate_eq_unit_average` and `complete_randomization_population_unit_gate_unbiased` additionally connect this target to the uniform-unit average of expected potential-outcome contrasts under integrable unit outcomes.

The expectation statement needs finite first moments.
The current Proposition 1 does not state this separately; making that regularity condition explicit would clarify the domain of its claim.

## The Dirichlet normalizing integral

Write $K=M+1$, $\alpha_+=\sum_a\alpha_a$, and

\[
k_\alpha(p)=\prod_a p_a^{\alpha_a-1},
\qquad
Z(\alpha)=\frac{\prod_a\Gamma(\alpha_a)}{\Gamma(\alpha_+)}.
\]

For positive shapes, the analytic identity used by the Lean development is

\[
\int_{\Delta^\circ_{K-1}}k_\alpha(p)\,dp=Z(\alpha).
\]

Here $dp$ means Lebesgue measure in the first $K-1$ coordinates, with the final coordinate determined by the unit-sum constraint.
This is the usual Dirichlet normalization; see the [Duke notes on the Dirichlet distribution](https://www2.stat.duke.edu/~st118/sta941/dirichlet.pdf).

A direct derivation starts from the product of Gamma integrals:

\[
\prod_a\Gamma(\alpha_a)
=\int_{(0,\infty)^K}e^{-\sum_a x_a}\prod_a x_a^{\alpha_a-1}\,dx.
\]

Set $t=\sum_a x_a$ and $x_a=tp_a$.
The absolute Jacobian in coordinates $(t,p_1,\ldots,p_{K-1})$ is $t^{K-1}$.
The powers of $t$ combine to $t^{\alpha_+-1}$, giving

\[
\prod_a\Gamma(\alpha_a)
=\left\{\int_0^\infty e^{-t}t^{\alpha_+-1}\,dt\right\}
\left\{\int_{\Delta^\circ_{K-1}}k_\alpha(p)\,dp\right\}.
\]

Tonelli applies because the integrand is nonnegative.
Positive shapes make the Gamma factors finite and strictly positive, so division by $\Gamma(\alpha_+)$ gives the identity.
For $K=1$, use the point mass at $p_1=1$.

The Lean proof uses successive Beta integrals instead of the single multivariate Gamma transformation above.
At dimension zero the chart is a single point with unit mass.
At dimension $n+1$, write the simplex vector as $(t,(1-t)q)$, with $0<t<1$ and $q$ in the dimension-$n$ chart.
The reference measure includes $(1-t)^n$, the Jacobian for scaling the $n$ free tail coordinates.
This measure is independent of the shape parameters.
Multiplying it by the density kernel produces a Beta integral in $t$ and the lower-dimensional Dirichlet integral:

\[
Z(\alpha)=B\!\left(\alpha_0,\sum_{a>0}\alpha_a\right)Z(\alpha_{\mathrm{tail}}).
\]

The Gamma factors cancel to give the displayed normalizer.
`simplexChart_hasDirichletNormalization` checks this induction, and `simplexChartVolume_real_univ` checks that the reference volume is $1/n!$.
`simplexChart_coordinate_measure` separately proves that the free-coordinate pushforward is ordinary Lebesgue measure restricted to the open simplex, using Tonelli and scalar volume scaling on each slice.
`coordinateSimplex_dirichlet_integral` then states the normalizing identity directly in coordinate Lebesgue measure.

The generic moment lemmas retain `HasDirichletNormalization` as a reusable interface.
`ConcreteDirichlet.lean` supplies its proof, so the concrete posterior, exposure, and bias corollaries have no such hypothesis.

## Posterior and realized exposure moments

Multiplying the density kernel by the categorical likelihood $p_m$ gives

\[
p_m k_\alpha(p)=k_{\alpha+e_m}(p).
\]

The Gamma recurrence implies

\[
\frac{Z(\alpha+e_m)}{Z(\alpha)}=\frac{\alpha_m}{\alpha_+}.
\]

Consequently, the posterior coordinate mean is

\[
E[\Pi_\ell\mid A_i=m]
=\frac{\int p_m p_\ell k_\alpha(p)\,dp}{\int p_m k_\alpha(p)\,dp}
=\frac{Z(\alpha+e_m+e_\ell)}{Z(\alpha+e_m)}
=\frac{\alpha_\ell+\mathbf1\{\ell=m\}}{\alpha_++1}.
\]

The numerator includes both parameter increments when $\ell=m$.
The code proves the kernel tilt and normalizer ratio rather than assuming this moment formula.
It also derives integrability of assignment-density terms from simplex bounds and the normalizing identity.

The realized exposure share includes the focal unit:

\[
p_\ell(A)=\frac{\mathbf1\{A_i=\ell\}}N
+\frac1N\sum_{r\ne i}\mathbf1\{A_r=\ell\}.
\]

For distinct units, the conditional categorical assignment mass gives joint arm mass $E[\Pi_m\Pi_\ell]$.
The focal arm's marginal mass is $E[\Pi_m]$.
Thus

\[
E[p_\ell(A)\mid A_i=m]
=\frac{\mathbf1\{m=\ell\}}N
+\frac{N-1}N\frac{E[\Pi_m\Pi_\ell]}{E[\Pi_m]}.
\]

Substituting the posterior mean above proves Proposition 2, using the proved normalizing integral.
The assignment-mass and focal-unit steps are checked independently of that integral in `ExposureMoments.lean`.

## The finite implementation library

For library vectors $\pi^{(k)}$ and deployment weights $w_k$, require nonnegative entries, unit-sum vectors, nonnegative weights, and $\sum_k w_k=1$.
The assignment law is

\[
\Pr(A=a)=\sum_k w_k\prod_i\pi^{(k)}_{a_i}.
\]

The code checks nonnegativity and normalization of this law and derives, for a positive focal-arm marginal,

\[
E[p_\ell(A)\mid A_i=m]
=\frac{\mathbf1\{m=\ell\}}N
+\frac{N-1}N
\frac{\sum_k w_k\pi^{(k)}_m\pi^{(k)}_\ell}{\sum_k w_k\pi^{(k)}_m}.
\]

This expression allows unbalanced marginals and boundary vectors with zero entries.
It uses the actual library moments, so substituting the ideal Dirichlet formula is unnecessary.
The theorem does not assert that a particular Sobol construction or set of historical deployment vectors has been verified.

## From cluster totals to the DM limit

For arm $a$, define $U_{j,a}=\sum_i\mathbf1\{A_{j,i}=a\}Y_{j,i}$ and $C_{j,a}=\sum_i\mathbf1\{A_{j,i}=a\}$.
Let $r_a=\Pr(A_{j,i}=a)>0$ and $q_{a\ell}=E[p_{j[\ell]}\mid A_{j,i}=a]$, common across units under the exchangeable assignment law.
The linear model and $E[\varepsilon_{j,i}\mid A_j]=0$ imply

\[
E[\mathbf1\{A_{j,i}=a\}\varepsilon_{j,i}]=0,
\qquad
E[\mathbf1\{A_{j,i}=a\}p_{j[\ell]}]=r_a q_{a\ell}.
\]

These are the selected residual and exposure-moment restrictions used in `LinearMean.lean`.
Integrating the selected outcome and summing over units yields

\[
E[U_{j,a}]=Nr_a\left(\beta_a+\sum_{\ell=1}^M\delta_{a,\ell}q_{a\ell}\right),
\qquad E[C_{j,a}]=Nr_a>0.
\]

With integrable cluster totals and i.i.d. clusters, the strong law applies to each total separately.
Their normalized sums converge almost surely, and division by the positive limiting count gives

\[
\frac{\sum_{j=1}^J U_{j,a}}{\sum_{j=1}^J C_{j,a}}
\longrightarrow
\frac{E[U_{j,a}]}{E[C_{j,a}]}
=\beta_a+\sum_{\ell=1}^M\delta_{a,\ell}q_{a\ell}.
\]

Subtracting the control limit and passing from almost-sure convergence to convergence in probability gives the manuscript's DM limit.
The Lean theorem uses pairwise independent, identically distributed cluster states, which suffices for the real-valued strong law and is implied by the paper's i.i.d. assumption.
No independence between numerator and denominator within a cluster is required.

Positive limiting counts also imply eventually positive denominators almost surely.
The empty-arm probabilities tend to zero.
For finitely many required arms, their union bound gives $\Pr(G_J)\to1$, where $G_J$ is the event that every required arm is nonempty.
For any estimator-deviation event $B_J$,

\[
\Pr(B_J\mid G_J)\le\frac{\Pr(B_J)}{\Pr(G_J)}\to0
\]

whenever $\Pr(B_J)\to0$.
The vanishing empty-arm probability and the conditioning bound are checked in `RatioLimit.lean`.

## Bias and interpretation

For the balanced Dirichlet law, put $\rho_T=1/(K\alpha+1)$ and $h=1/N+(N-1)\rho_T/N$.
The derived exposure formula equals $h\mathbf1\{a=\ell\}+(1-h)/K$.
Subtracting the model-implied GATE gives

\[
\operatorname{Bias}_m
=\frac{N-1}N(1-\rho_T)
\left\{\frac1K\sum_{\ell=1}^M(\delta_{m,\ell}-\delta_{0,\ell})-\delta_{m,m}\right\}.
\]

`dirichlet_exposure_bias_from_normalization` checks the substitution from the derived density-based exposure moments into this expression.
`concrete_dirichlet_exposure_bias` supplies the normalization proof and gives the result for the concrete Dirichlet law.
The result is a difference between a probability limit and the GATE.
It is not an exact expectation of the finite-sample DM ratio.
At $N=1$ the exposure is determined by the focal arm and the displayed bias is zero.
With all exposure slopes zero, it is also zero.
The cluster-uniform limit as $\alpha\downarrow0$ is a boundary limit; the Dirichlet density calculations themselves require $\alpha>0$.

The exact enumeration tests cover $N\in\{1,2,4\}$, three positive Dirichlet concentrations, all labeled focal units and arm pairs, and a nonuniform finite library containing a boundary vector.
They compare the closed forms with rational sums over assignments and distinguish ratios of expectations from expectations of ratios.
