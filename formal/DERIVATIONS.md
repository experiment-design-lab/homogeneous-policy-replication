# Mathematical derivations

These calculations follow Appendix C of the Supplementary Material.
The [proof map](PROOF_MAP.md) identifies the corresponding Lean results and their assumptions.

## Proposition 1. Unbiasedness under complete cluster randomization

Fix the sample $\mathcal S$ of potential outcomes.
With equal cluster size $N$ and $J_a>0$ clusters assigned to arm $a\in\{0,m\}$, the denominator for that arm in Equation (4) is $NJ_a$.
Under complete cluster randomization, $\Pr_D[A_{j,i}=a\mid\mathcal S]=J_a/J$.
Each unit's potential outcome therefore has expected weight $(J_a/J)/(NJ_a)=1/(JN)$ in the corresponding arm mean, giving Equation (S2).

$$
E_D[\widehat\Psi_m^{\mathrm{DM}}\mid\mathcal S]
=\frac{1}{JN}\sum_{j=1}^J\sum_{i=1}^N
\left\{Y_{j,i}(\bar{\mathbf m}_j)-Y_{j,i}(\bar{\mathbf 0}_j)\right\}.
$$

Suppose the unit potential outcomes under both uniform policies have finite first moments.
The clusters have the same distribution, so averaging over cluster sampling gives Equation (3) as the expectation of the estimator.

$$
E_{\mathcal S,D}[\widehat\Psi_m^{\mathrm{DM}}]
=E_{j,i}\!\left[Y_{j,i}(\bar{\mathbf m}_j)-Y_{j,i}(\bar{\mathbf 0}_j)\right]
=\Psi_m^{\mathrm{GATE}}.
$$

This expectation calculation allows dependence among units in the same cluster.

## Proposition 2. Conditional exposure moments

Write $\boldsymbol{\alpha}=(\alpha_0,\ldots,\alpha_M)^\top$ for the vector of Dirichlet shape parameters and $\alpha_+=\sum_{a=0}^M\alpha_a$.
In (14), $\alpha_a=\bar\alpha$ for every arm, so $\alpha_+=(M+1)\bar\alpha$.
In (16), $\alpha_a=\kappa w_a$ and $\alpha_+=\kappa$.

### Conditioning on the focal assignment

For a probability vector $\boldsymbol{\pi}$, let $k_{\boldsymbol{\alpha}}(\boldsymbol{\pi})=\prod_{a=0}^M\pi[a]^{\alpha_a-1}$ and let $Z(\boldsymbol{\alpha})$ be its integral over the simplex.
The probability of $A_{j,i}=m$ given $\boldsymbol{\Pi}_j=\boldsymbol{\pi}$ is $\pi[m]$.
Writing $\mathbf e_m$ for the vector with a one at $m$ and zeros elsewhere gives

$$
\pi[m]k_{\boldsymbol{\alpha}}(\boldsymbol{\pi})=k_{\boldsymbol{\alpha}+\mathbf e_m}(\boldsymbol{\pi}),
\qquad
\frac{Z(\boldsymbol{\alpha}+\mathbf e_m)}{Z(\boldsymbol{\alpha})}=\frac{\alpha_m}{\alpha_+}.
$$

The second identity follows from the normalizing integral below and the Gamma recurrence.
Applying it to the updated shape vector gives

$$
E[\Pi_j[\ell]\mid A_{j,i}=m]
=\frac{Z(\boldsymbol{\alpha}+\mathbf e_m+\mathbf e_\ell)}{Z(\boldsymbol{\alpha}+\mathbf e_m)}
=\frac{\alpha_\ell+\mathbf{1}\{\ell=m\}}{\alpha_++1}.
$$

For $r\ne i$, conditional independence given $\boldsymbol{\Pi}_j$ makes this the probability that unit $r$ receives $\ell$ given that unit $i$ receives $m$.
Unit $i$ itself contributes $\mathbf{1}\{\ell=m\}$ to the count in arm $\ell$.
Thus

$$
E[p_{j[\ell]}(\mathbf A_j)\mid A_{j,i}=m]
=\frac{\mathbf{1}\{\ell=m\}}{N_j}
+\frac{N_j-1}{N_j}
\frac{\alpha_\ell+\mathbf{1}\{\ell=m\}}{\alpha_++1}.
$$

Setting every shape to $\bar\alpha$ gives (17) and (18).
As $\bar\alpha\downarrow0$, the expected share tends to $\mathbf{1}\{\ell=m\}$.
As $\bar\alpha\uparrow\infty$, each of the other units has limiting conditional probability $1/(M+1)$ of receiving $\ell$, giving $\mathbf{1}\{\ell=m\}/N_j+(N_j-1)/(N_j(M+1))$.

### Within-cluster treatment correlation

Let $w_m=\alpha_m/\alpha_+$, with $0<w_m<1$.
For distinct units, the probability that both receive $m$ is $w_m(\alpha_m+1)/(\alpha_++1)$.
Subtracting $w_m^2$ and dividing by the variance of either indicator gives

$$
\frac{w_m(\alpha_m+1)/(\alpha_++1)-w_m^2}{w_m(1-w_m)}
=\frac{1}{\alpha_++1}.
$$

This gives $\rho_T(\bar\alpha)=1/((M+1)\bar\alpha+1)$ in (15) and $1/(\kappa+1)$ under (16).

### Finite implementation library

For the $K$ probability vectors in Section 5.1, write $\lambda_k$ for the probability of selecting $\boldsymbol{\pi}^{(k)}$, with $\lambda_k\ge0$ and $\sum_{k=1}^K\lambda_k=1$.
The probability of a particular labeled assignment is

$$
\Pr_D[\mathbf A_j=\mathbf a_j]
=\sum_{k=1}^K\lambda_k\prod_{i=1}^{N_j}\pi^{(k)}[a_{j,i}].
$$

For a positive marginal probability of arm $m$, the same decomposition gives

$$
E[p_{j[\ell]}(\mathbf A_j)\mid A_{j,i}=m]
=\frac{\mathbf{1}\{\ell=m\}}{N_j}
+\frac{N_j-1}{N_j}
\frac{\sum_{k=1}^K\lambda_k\pi^{(k)}[m]\pi^{(k)}[\ell]}
     {\sum_{k=1}^K\lambda_k\pi^{(k)}[m]}.
$$

This formula allows individual library vectors to have zero entries.
Use these moments in (19) when tuning a finite-library design.

## Section 5.3. Probability limit and bias of the difference-in-means estimator

For a fixed two-stage design with common cluster size $N$, define the totals in Appendix C.3 by

$$
U_{j,a}=\sum_{i=1}^N Y_{j,i}\mathbf{1}\{A_{j,i}=a\},
\qquad
N_{j,a}=\sum_{i=1}^N\mathbf{1}\{A_{j,i}=a\}.
$$

Let $r_a=\Pr_D[A_{j,i}=a]>0$ and $q_{a\ell}=E[p_{j[\ell]}(\mathbf A_j)\mid A_{j,i}=a]$.
Exchangeability of assignments within a cluster makes these quantities common across units.
The conditional mean restriction $E[\varepsilon_{j,i}\mid\mathbf A_j]=0$ and the definition of $q_{a\ell}$ give

$$
E[\mathbf{1}\{A_{j,i}=a\}\varepsilon_{j,i}]=0,
\qquad
E[\mathbf{1}\{A_{j,i}=a\}p_{j[\ell]}(\mathbf A_j)]=r_a q_{a\ell}.
$$

With $c$ absorbed into $\boldsymbol{\delta}$ in (10), summing over units gives

$$
E[U_{j,a}]=Nr_a\left(\beta_a+\sum_{\ell=1}^M\delta_{a,\ell}q_{a\ell}\right),
\qquad E[N_{j,a}]=Nr_a>0.
$$

For i.i.d. clusters with finite first moments, the strong law applies to each total separately.
The numerator and denominator may be dependent within a cluster.
Dividing their limits gives

$$
\frac{\sum_{j=1}^J U_{j,a}}{\sum_{j=1}^J N_{j,a}}
\xrightarrow{p}
\frac{E[U_{j,a}]}{E[N_{j,a}]}
=\beta_a+\sum_{\ell=1}^M\delta_{a,\ell}q_{a\ell}.
$$

Subtracting the control limit from the limit for arm $m$ gives (19).

### Symmetric Dirichlet design

Under uniform assignment to arm $a$, the share in arm $\ell$ is $\mathbf{1}\{\ell=a\}$.
Subtracting the GATE $(\beta_m+\delta_{m,m})-\beta_0$ in (11) from (19) cancels the intercepts, leaving

$$
\mathrm{Bias}_m(\bar\alpha)
=\sum_{\ell=1}^M\delta_{m,\ell}(q_{m\ell}-\mathbf{1}\{\ell=m\})
-\sum_{\ell=1}^M\delta_{0,\ell}q_{0\ell}.
$$

For the symmetric Dirichlet design in (14), we can write (18) as

$$
q_{a\ell}-\mathbf{1}\{\ell=a\}
=\frac{N-1}{N}\{1-\rho_T(\bar\alpha)\}
\left(\frac{1}{M+1}-\mathbf{1}\{\ell=a\}\right).
$$

Since both sums start at $\ell=1$, the indicator picks out $\delta_{m,m}$ in the first sum and is zero throughout the second.
Factoring out the common term gives (20).

$$
\mathrm{Bias}_m(\bar\alpha)
=\frac{N-1}{N}\{1-\rho_T(\bar\alpha)\}
\left[\frac{1}{M+1}\sum_{\ell=1}^M(\delta_{m,\ell}-\delta_{0,\ell})-\delta_{m,m}\right].
$$

The probability-limit bias vanishes when $N=1$ or all exposure slopes are zero.
Section 5.4 uses it to approximate finite-sample bias for tuning.

### Conditioning on every arm being represented

The moments above use the assignment law $D$ before the redraw rule in Appendix B.
For each arm, the normalized count converges almost surely to $Nr_a>0$.
With finitely many arms, the union bound gives

$$
\Pr_D[\mathbf A\notin\mathcal V]
\le \sum_{a=0}^M \Pr_D\!\left[\sum_{j=1}^J N_{j,a}=0\right]\to0.
$$

For any estimation-error event $B_J$ whose probability tends to zero,

$$
\Pr_{\mathcal S,D}[B_J\mid\mathbf A\in\mathcal V]
\le\frac{\Pr_{\mathcal S,D}[B_J]}{\Pr_D[\mathbf A\in\mathcal V]}\to0.
$$

Thus conditioning on every arm being represented preserves (19).

## The Dirichlet normalizing integral

For positive shapes, the normalizing integral used in Proposition 2 is

$$
Z(\boldsymbol{\alpha})=\int_{\Delta_M^\circ} k_{\boldsymbol{\alpha}}(\boldsymbol{\pi})\,d\boldsymbol{\pi}
=\frac{\prod_{a=0}^M\Gamma(\alpha_a)}{\Gamma(\alpha_+)}.
$$

Here $d\boldsymbol{\pi}$ denotes Lebesgue measure in the first $M$ coordinates, with the last coordinate determined by the unit-sum constraint.
The Lean proof proceeds by induction on the dimension.
In dimension zero the simplex is a point with unit mass.
In dimension $n+1$, write $\boldsymbol{\pi}=(t,(1-t)\mathbf q)$ with $0<t<1$ and $\mathbf q$ in the dimension-$n$ simplex.
Scaling the $n$ free coordinates of $\mathbf q$ gives a Jacobian factor $(1-t)^n$.
Integrating first over the smaller simplex and then over $t$ gives

$$
Z(\boldsymbol{\alpha})=B\!\left(\alpha_0,\sum_{a>0}\alpha_a\right)Z(\boldsymbol{\alpha}_{\mathrm{tail}}).
$$

Substituting the Beta integral and cancelling Gamma factors gives the normalizer.
`simplexChart_hasDirichletNormalization` checks the induction.
`simplexChart_coordinate_measure` identifies the measure on the free coordinates, and `coordinateSimplex_dirichlet_integral` states the result in those coordinates.
