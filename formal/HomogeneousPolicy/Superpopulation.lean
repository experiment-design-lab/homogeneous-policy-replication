module

public import HomogeneousPolicy.CompleteRandomization
public import Mathlib.Probability.IdentDistrib

/-!
# Population expectation for the cluster-uniform benchmark

Random potential-outcome schedules are sampled independently of the uniform shuffle.
Integrability is imposed on each uniform-policy cluster mean used by the estimator.
Identically distributed cluster contrasts identify the population GATE.
Independence among sampled clusters is not needed for this expectation identity.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace HomogeneousPolicy

universe u v w z

variable {Ω : Type z} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integral_average {C : Type u} [Fintype C] (f : C → Ω → ℝ)
    (hf : ∀ j, Integrable (f j) μ) :
    (∫ ω, average (fun j => f j ω) ∂μ) = average (fun j => ∫ ω, f j ω ∂μ) := by
  unfold average
  rw [integral_div, integral_finsetSum Finset.univ (fun j _ => hf j)]

variable {C : Type u} {U : Type v} {Arm : Type w}
    [Fintype C] [Fintype U] [DecidableEq Arm]

theorem integrable_clusterArmMean
    (Y : Ω → PotentialOutcomes C U Arm) (T : C → Arm) (a : Arm)
    (hY : ∀ j, Integrable (fun ω => clusterMean (Y ω) a j) μ) :
    Integrable (fun ω => clusterArmMean (Y ω) T a) μ := by
  unfold clusterArmMean
  exact (integrable_finsetSum Finset.univ
    (fun j _ => (hY j).const_mul (armIndicator (T j) a))).div_const _

theorem integrable_unitDM
    (Y : Ω → PotentialOutcomes C U Arm) (T : C → Arm) (m control : Arm)
    (hm : ∀ j, Integrable (fun ω => clusterMean (Y ω) m j) μ)
    (hc : ∀ j, Integrable (fun ω => clusterMean (Y ω) control j) μ) :
    Integrable (fun ω => unitDM (Y ω) T m control) μ := by
  simp_rw [unitDM_eq_clusterDM, clusterDM]
  exact (integrable_clusterArmMean Y T m hm).sub
    (integrable_clusterArmMean Y T control hc)

/-- The population GATE is the expected uniform-policy contrast in a sampled cluster. -/
def populationGate (Y : Ω → PotentialOutcomes C U Arm) (m control : Arm) (j₀ : C)
    (μ : Measure Ω) : ℝ :=
  ∫ ω, clusterMean (Y ω) m j₀ - clusterMean (Y ω) control j₀ ∂μ

/-- Proposition 1, integrating both the sample and independent shuffle laws. -/
theorem complete_randomization_population_unbiased
    [DecidableEq C] [Nonempty C] [Nonempty U]
    (Y : Ω → PotentialOutcomes C U Arm) (template : C → Arm) (m control : Arm) (j₀ : C)
    (hm : 0 < armCount template m) (hc : 0 < armCount template control)
    (hYm : ∀ j, Integrable (fun ω => clusterMean (Y ω) m j) μ)
    (hYc : ∀ j, Integrable (fun ω => clusterMean (Y ω) control j) μ)
    (hident : ∀ j, IdentDistrib
      (fun ω => clusterMean (Y ω) m j - clusterMean (Y ω) control j)
      (fun ω => clusterMean (Y ω) m j₀ - clusterMean (Y ω) control j₀) μ μ) :
    average (fun σ : Equiv.Perm C =>
      ∫ ω, unitDM (Y ω) (shuffled template σ) m control ∂μ) =
        populationGate Y m control j₀ μ := by
  rw [← integral_average _ (fun σ =>
    integrable_unitDM Y (shuffled template σ) m control hYm hYc)]
  have hpoint (ω : Ω) :=
    complete_randomization_unitDM_unbiased (Y ω) template m control hm hc
  simp_rw [hpoint]
  change (∫ ω, average (fun j =>
    clusterMean (Y ω) m j - clusterMean (Y ω) control j) ∂μ) = _
  rw [integral_average (fun j ω =>
    clusterMean (Y ω) m j - clusterMean (Y ω) control j)
    (fun j => (hYm j).sub (hYc j))]
  simp_rw [(hident _).integral_eq]
  exact average_const _

omit [Fintype C] [DecidableEq Arm] in
/-- The population cluster contrast equals the uniform-unit average of expected contrasts. -/
theorem populationGate_eq_unit_average
    (Y : Ω → PotentialOutcomes C U Arm) (m control : Arm) (j₀ : C)
    (hY : ∀ i, Integrable
      (fun ω => uniformPotential (Y ω) m j₀ i - uniformPotential (Y ω) control j₀ i) μ) :
    populationGate Y m control j₀ μ =
      average (fun i => ∫ ω,
        uniformPotential (Y ω) m j₀ i - uniformPotential (Y ω) control j₀ i ∂μ) := by
  have hpoint (ω : Ω) : clusterMean (Y ω) m j₀ - clusterMean (Y ω) control j₀ =
      average (fun i => uniformPotential (Y ω) m j₀ i - uniformPotential (Y ω) control j₀ i) := by
    unfold clusterMean average
    rw [← sub_div, ← Finset.sum_sub_distrib]
  unfold populationGate
  simp_rw [hpoint]
  exact integral_average _ hY

/-- Proposition 1 with integrable unit potential outcomes and the unit-weighted target. -/
theorem complete_randomization_population_unit_gate_unbiased
    [DecidableEq C] [Nonempty C] [Nonempty U]
    (Y : Ω → PotentialOutcomes C U Arm) (template : C → Arm) (m control : Arm) (j₀ : C)
    (hm : 0 < armCount template m) (hc : 0 < armCount template control)
    (hYm : ∀ j i, Integrable (fun ω => uniformPotential (Y ω) m j i) μ)
    (hYc : ∀ j i, Integrable (fun ω => uniformPotential (Y ω) control j i) μ)
    (hident : ∀ j, IdentDistrib
      (fun ω => clusterMean (Y ω) m j - clusterMean (Y ω) control j)
      (fun ω => clusterMean (Y ω) m j₀ - clusterMean (Y ω) control j₀) μ μ) :
    average (fun σ : Equiv.Perm C =>
      ∫ ω, unitDM (Y ω) (shuffled template σ) m control ∂μ) =
        average (fun i => ∫ ω,
          uniformPotential (Y ω) m j₀ i - uniformPotential (Y ω) control j₀ i ∂μ) := by
  have hcm (j : C) : Integrable (fun ω => clusterMean (Y ω) m j) μ :=
    (integrable_finsetSum Finset.univ (fun i _ => hYm j i)).div_const _
  have hcc (j : C) : Integrable (fun ω => clusterMean (Y ω) control j) μ :=
    (integrable_finsetSum Finset.univ (fun i _ => hYc j i)).div_const _
  rw [complete_randomization_population_unbiased Y template m control j₀ hm hc hcm hcc hident]
  exact populationGate_eq_unit_average Y m control j₀ (fun i => (hYm j₀ i).sub (hYc j₀ i))

end HomogeneousPolicy
