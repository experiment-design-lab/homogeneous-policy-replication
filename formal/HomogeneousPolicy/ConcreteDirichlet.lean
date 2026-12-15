module

public import HomogeneousPolicy.SimplexCoordinates

/-!
# Dirichlet results with a proved reference measure

An arbitrary finite nonempty arm set is indexed by the normalized simplex chart.
All normalization, measurability, and positivity inputs are discharged here.
The exposure and model-bias corollaries have no analytic normalization hypothesis.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace HomogeneousPolicy

theorem dirichletNormalization_reindex
    {A B S : Type*} [Fintype A] [Fintype B] [MeasurableSpace S]
    (e : B ≃ A) (ν : Measure S) (p : S → A → ℝ)
    (hZ : HasDirichletNormalization ν p) :
    HasDirichletNormalization ν (fun s b => p s (e b)) := by
  intro α hα
  have hk (s : S) : dirichletKernel α (fun b => p s (e b)) =
      dirichletKernel (fun a => α (e.symm a)) (p s) := by
    unfold dirichletKernel
    simpa only [e.symm_apply_apply] using
      (Equiv.prod_comp e (fun a => p s a ^ (α (e.symm a) - 1)))
  have hprod : (∏ b : B, Real.Gamma (α b)) =
      ∏ a : A, Real.Gamma (α (e.symm a)) := by
    simpa only [e.symm_apply_apply] using (Equiv.prod_comp e (fun a => Real.Gamma (α (e.symm a))))
  have hsum : (∑ b : B, α b) = ∑ a : A, α (e.symm a) := by
    simpa only [e.symm_apply_apply] using (Equiv.sum_comp e (fun a => α (e.symm a)))
  simp_rw [hk]
  rw [hZ _ (fun a => hα (e.symm a))]
  unfold dirichletNormalizer
  rw [hprod, hsum]

variable (Arm : Type*) [Fintype Arm] [Nonempty Arm]

def simplexArmEquiv : Arm ≃ Fin ((Fintype.card Arm - 1) + 1) :=
  (Fintype.equivFin Arm).trans
    (finCongr (Nat.sub_add_cancel (Nat.succ_le_iff.mpr Fintype.card_pos)).symm)

abbrev ArmSimplex := SimplexChart (Fintype.card Arm - 1)

def armSimplexVolume : Measure (ArmSimplex Arm) := simplexChartVolume (Fintype.card Arm - 1)

def armSimplexPoint (s : ArmSimplex Arm) (a : Arm) : ℝ :=
  simplexChartPoint (Fintype.card Arm - 1) s (simplexArmEquiv Arm a)

theorem armSimplexPoint_positive (s : ArmSimplex Arm) (a : Arm) : 0 < armSimplexPoint Arm s a :=
  simplexChartPoint_positive _ s _

theorem armSimplexPoint_sum (s : ArmSimplex Arm) : ∑ a : Arm, armSimplexPoint Arm s a = 1 := by
  unfold armSimplexPoint
  rw [Equiv.sum_comp]
  exact simplexChartPoint_sum _ s

theorem armSimplexPoint_measurable (a : Arm) : Measurable (fun s => armSimplexPoint Arm s a) :=
  simplexChartPoint_measurable _ _

/-- The analytic input to the generic moment theorems is now a proved theorem. -/
theorem armSimplex_hasDirichletNormalization :
    HasDirichletNormalization (armSimplexVolume Arm) (armSimplexPoint Arm) :=
  dirichletNormalization_reindex (simplexArmEquiv Arm) _ _ (simplexChart_hasDirichletNormalization _)

variable {Arm} [DecidableEq Arm] {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]

omit [Nonempty U] [DecidableEq Arm] in
/-- The induced finite assignment law has total probability one. -/
theorem concrete_dirichlet_assignment_mass_sum (α : Arm → ℝ) (hα : ∀ a, 0 < α a) :
    (∑ A : U → Arm, dirichletAssignmentMass (armSimplexVolume Arm) (armSimplexPoint Arm) α A) = 1 :=
  dirichlet_assignment_mass_sum _ _ (armSimplexPoint_measurable Arm)
    (armSimplexPoint_positive Arm) (armSimplexPoint_sum Arm)
    (armSimplex_hasDirichletNormalization Arm) α hα

omit [DecidableEq Arm] [DecidableEq U] [Nonempty U] in
theorem concrete_dirichlet_assignment_mass_nonneg
    (α : Arm → ℝ) (hα : ∀ a, 0 < α a) (A : U → Arm) :
    0 ≤ dirichletAssignmentMass (armSimplexVolume Arm) (armSimplexPoint Arm) α A :=
  dirichlet_assignment_mass_nonneg _ _ (armSimplexPoint_positive Arm) α hα A

/-- The conditional vector mean under the concrete Dirichlet reference measure. -/
theorem concrete_dirichlet_posterior_mean (α : Arm → ℝ) (hα : ∀ a, 0 < α a) (m ℓ : Arm) :
    (∫ s, armSimplexPoint Arm s m * armSimplexPoint Arm s ℓ *
      dirichletKernel α (armSimplexPoint Arm s) ∂armSimplexVolume Arm) /
      (∫ s, armSimplexPoint Arm s m * dirichletKernel α (armSimplexPoint Arm s)
        ∂armSimplexVolume Arm) =
      (α ℓ + armIndicator ℓ m) / ((∑ a : Arm, α a) + 1) :=
  dirichlet_posterior_mean _ _ (armSimplexPoint_positive Arm)
    (armSimplex_hasDirichletNormalization Arm) α hα m ℓ

/-- Proposition 2 for arbitrary positive shapes, with normalization proved. -/
theorem concrete_dirichlet_conditional_exposure
    (α : Arm → ℝ) (hα : ∀ a, 0 < α a) (i : U) (m ℓ : Arm) :
    conditionalExposure (dirichletAssignmentMass (armSimplexVolume Arm)
      (armSimplexPoint Arm) α) i m ℓ =
      armIndicator m ℓ / (Fintype.card U : ℝ) +
        ((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ) *
          ((α ℓ + armIndicator ℓ m) / ((∑ a : Arm, α a) + 1)) :=
  dirichlet_conditional_exposure _ _ (armSimplexPoint_positive Arm) (armSimplexPoint_sum Arm)
    (armSimplex_hasDirichletNormalization Arm) α hα
    (dirichlet_assignment_integrable _ _ (armSimplexPoint_measurable Arm)
      (armSimplexPoint_positive Arm) (armSimplexPoint_sum Arm)
      (armSimplex_hasDirichletNormalization Arm) α hα) i m ℓ

/-- The manuscript's balanced moment formula, without an unproved integral input. -/
theorem concrete_balanced_dirichlet_exposure (α : ℝ) (hα : 0 < α) (i : U) (m ℓ : Arm) :
    conditionalExposure (dirichletAssignmentMass (armSimplexVolume Arm)
      (armSimplexPoint Arm) (fun _ => α)) i m ℓ =
      armIndicator m ℓ / (Fintype.card U : ℝ) +
        ((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ) *
          ((α + armIndicator m ℓ) / ((Fintype.card Arm : ℝ) * α + 1)) :=
  balanced_dirichlet_exposure_from_normalization _ _ (armSimplexPoint_measurable Arm)
    (armSimplexPoint_positive Arm) (armSimplexPoint_sum Arm)
    (armSimplex_hasDirichletNormalization Arm) α hα i m ℓ

section Bias

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The exposure-to-bias substitution (`eq:dm-bias`) for the concrete Dirichlet law. -/
theorem concrete_dirichlet_exposure_bias
    (α : ℝ) (hα : 0 < α) (i : U) (m : I) (βm β0 : ℝ) (δm δ0 : I → ℝ) :
    let ν := armSimplexVolume (Option I)
    let p := armSimplexPoint (Option I)
    let ρ := 1 / (((Fintype.card I : ℝ) + 1) * α + 1)
    exposureMeanContrast βm β0 δm δ0
      (fun ℓ => conditionalExposure (dirichletAssignmentMass ν p (fun _ => α)) i (some m) (some ℓ))
      (fun ℓ => conditionalExposure (dirichletAssignmentMass ν p (fun _ => α)) i none (some ℓ)) -
        linearGate βm β0 δm m =
      (((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ)) * (1 - ρ) *
        ((1 / ((Fintype.card I : ℝ) + 1)) * (∑ ℓ : I, (δm ℓ - δ0 ℓ)) - δm m) :=
  dirichlet_exposure_bias_from_normalization _ _ (armSimplexPoint_measurable (Option I))
    (armSimplexPoint_positive (Option I)) (armSimplexPoint_sum (Option I))
    (armSimplex_hasDirichletNormalization (Option I)) α hα i m βm β0 δm δ0

end Bias

end HomogeneousPolicy
