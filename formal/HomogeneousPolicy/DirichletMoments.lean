module

public import HomogeneousPolicy.ExposureMoments
public import HomogeneousPolicy.BiasAlgebra
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Dirichlet moments from the simplex normalizing integral

Generic moment theorems use a normalization certificate for their reference measure.
SimplexNormalization and SimplexCoordinates prove it for coordinate simplex volume.
ConcreteDirichlet discharges the certificate in the exposure and bias corollaries.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace HomogeneousPolicy

variable {Arm : Type*} [Fintype Arm] [DecidableEq Arm] [Nonempty Arm]

def dirichletNormalizer (α : Arm → ℝ) : ℝ :=
  (∏ a : Arm, Real.Gamma (α a)) / Real.Gamma (∑ a : Arm, α a)

def addObservation (α : Arm → ℝ) (m : Arm) : Arm → ℝ :=
  fun a => α a + armIndicator a m

omit [DecidableEq Arm] in
theorem positive_shape_sum (α : Arm → ℝ) (hα : ∀ a, 0 < α a) :
    0 < ∑ a : Arm, α a :=
  Finset.sum_pos (fun a _ => hα a) Finset.univ_nonempty

omit [Nonempty Arm] [Fintype Arm] in
theorem addObservation_positive (α : Arm → ℝ) (hα : ∀ a, 0 < α a) (m : Arm) :
    ∀ a, 0 < addObservation α m a := by
  intro a
  by_cases h : a = m
  · simpa only [addObservation, armIndicator, ite_eq_left h] using add_pos (hα a) zero_lt_one
  · simpa only [addObservation, armIndicator, ite_eq_right h, add_zero] using hα a

omit [Nonempty Arm] in
theorem addObservation_sum (α : Arm → ℝ) (m : Arm) :
    (∑ a : Arm, addObservation α m a) = (∑ a : Arm, α a) + 1 := by
  simp [addObservation, armIndicator, Finset.sum_add_distrib]

omit [DecidableEq Arm] in
theorem dirichletNormalizer_positive (α : Arm → ℝ) (hα : ∀ a, 0 < α a) :
    0 < dirichletNormalizer α := by
  exact div_pos (Finset.prod_pos (fun a _ => Real.Gamma_pos_of_pos (hα a)))
    (Real.Gamma_pos_of_pos (positive_shape_sum α hα))

theorem dirichletNormalizer_observation_ratio
    (α : Arm → ℝ) (hα : ∀ a, 0 < α a) (m : Arm) :
    dirichletNormalizer (addObservation α m) / dirichletNormalizer α =
      α m / (∑ a : Arm, α a) := by
  have hf (a : Arm) : Real.Gamma (addObservation α m a) =
      (if a = m then α m else 1) * Real.Gamma (α a) := by
    by_cases h : a = m
    · subst a
      simp [addObservation, armIndicator, Real.Gamma_add_one (ne_of_gt (hα m))]
    · simp [addObservation, armIndicator, h]
  unfold dirichletNormalizer
  rw [addObservation_sum]
  simp_rw [hf, Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [Real.Gamma_add_one (ne_of_gt (positive_shape_sum α hα))]
  have hp : (∏ a : Arm, Real.Gamma (α a)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun a _ => Real.Gamma_pos_of_pos (hα a)))
  have hs : Real.Gamma (∑ a : Arm, α a) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (positive_shape_sum α hα))
  field_simp [hp, hs, ne_of_gt (positive_shape_sum α hα)]

/-- Unnormalized Dirichlet density on the open simplex. -/
def dirichletKernel (α p : Arm → ℝ) : ℝ := ∏ a : Arm, p a ^ (α a - 1)

omit [Nonempty Arm] in
theorem dirichletKernel_tilt (α p : Arm → ℝ) (hp : ∀ a, 0 < p a) (m : Arm) :
    dirichletKernel (addObservation α m) p = p m * dirichletKernel α p := by
  have hf (a : Arm) : p a ^ (addObservation α m a - 1) =
      (if a = m then p m else 1) * p a ^ (α a - 1) := by
    by_cases h : a = m
    · subst a
      simp only [addObservation, armIndicator, ite_true, add_sub_cancel_right]
      calc
        p m ^ α m = p m ^ ((α m - 1) + 1) := by congr 1; ring
        _ = p m ^ (α m - 1) * p m := by rw [Real.rpow_add (hp m), Real.rpow_one]
        _ = p m * p m ^ (α m - 1) := mul_comm _ _
    · simp [addObservation, armIndicator, h]
  unfold dirichletKernel
  simp_rw [hf, Finset.prod_mul_distrib]
  simp

variable {S : Type*} [MeasurableSpace S] (ν : Measure S) (p : S → Arm → ℝ)

/-- A normalization certificate, proved for the concrete simplex reference measure. -/
def HasDirichletNormalization : Prop :=
  ∀ α : Arm → ℝ, (∀ a, 0 < α a) →
    (∫ s, dirichletKernel α (p s) ∂ν) = dirichletNormalizer α

/-- First moments follow by shifting a density exponent and using the Gamma recurrence. -/
theorem dirichlet_first_moment
    (hp : ∀ s a, 0 < p s a) (hZ : HasDirichletNormalization ν p)
    (α : Arm → ℝ) (hα : ∀ a, 0 < α a) (m : Arm) :
    (∫ s, p s m * dirichletKernel α (p s) ∂ν) / dirichletNormalizer α =
      α m / (∑ a : Arm, α a) := by
  have ht (s : S) := dirichletKernel_tilt α (p s) (hp s) m
  simp_rw [← ht]
  rw [hZ _ (addObservation_positive α hα m)]
  exact dirichletNormalizer_observation_ratio α hα m

/-- Bayes tilting by one categorical observation gives the conditional vector mean. -/
theorem dirichlet_posterior_mean
    (hp : ∀ s a, 0 < p s a) (hZ : HasDirichletNormalization ν p)
    (α : Arm → ℝ) (hα : ∀ a, 0 < α a) (m ℓ : Arm) :
    (∫ s, p s m * p s ℓ * dirichletKernel α (p s) ∂ν) /
      (∫ s, p s m * dirichletKernel α (p s) ∂ν) =
        (α ℓ + armIndicator ℓ m) / ((∑ a : Arm, α a) + 1) := by
  have ht (s : S) := dirichletKernel_tilt α (p s) (hp s) m
  have hnum (s : S) : p s m * p s ℓ * dirichletKernel α (p s) =
      p s ℓ * dirichletKernel (addObservation α m) (p s) := by
    rw [ht]
    ring
  simp_rw [hnum, ← ht]
  rw [hZ _ (addObservation_positive α hα m)]
  rw [dirichlet_first_moment ν p hp hZ _ (addObservation_positive α hα m) ℓ]
  rw [addObservation_sum]
  rfl

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The finite assignment law obtained by mixing categorical assignments over the density. -/
def dirichletAssignmentMass (α : Arm → ℝ) (A : U → Arm) : ℝ :=
  (∫ s, categoricalMass (p s) A * dirichletKernel α (p s) ∂ν) / dirichletNormalizer α

omit [DecidableEq Arm] [DecidableEq U] in
theorem dirichlet_assignment_integrable
    (hP : ∀ a, Measurable (fun s => p s a))
    (hp : ∀ s a, 0 < p s a) (hsum : ∀ s, ∑ a : Arm, p s a = 1)
    (hZ : HasDirichletNormalization ν p) (α : Arm → ℝ) (hα : ∀ a, 0 < α a)
    (A : U → Arm) :
    Integrable (fun s => categoricalMass (p s) A * dirichletKernel α (p s)) ν := by
  have hK : Integrable (fun s => dirichletKernel α (p s)) ν := by
    apply Integrable.of_integral_ne_zero
    rw [hZ α hα]
    exact ne_of_gt (dirichletNormalizer_positive α hα)
  have hKm : Measurable (fun s => dirichletKernel α (p s)) :=
    Finset.measurable_prod Finset.univ (fun a _ => (hP a).pow_const (α a - 1))
  have hAm : Measurable (fun s => categoricalMass (p s) A) :=
    Finset.measurable_prod Finset.univ (fun i _ => hP (A i))
  have hKn (s : S) : 0 ≤ dirichletKernel α (p s) :=
    Finset.prod_nonneg (fun a _ => Real.rpow_nonneg (le_of_lt (hp s a)) _)
  have hAn (s : S) : 0 ≤ categoricalMass (p s) A :=
    categorical_mass_nonneg _ (fun a => le_of_lt (hp s a)) A
  have hAb (s : S) : categoricalMass (p s) A ≤ 1 := by
    apply Finset.prod_le_one₀ (fun i _ => le_of_lt (hp s (A i)))
    intro i _
    calc
      p s (A i) ≤ ∑ a : Arm, p s a :=
        Finset.single_le_sum (fun a _ => le_of_lt (hp s a)) (Finset.mem_univ (A i))
      _ = 1 := hsum s
  apply hK.mono_nonneg (hAm.mul hKm).aestronglyMeasurable
  · exact ae_of_all _ (fun s => mul_nonneg (hAn s) (hKn s))
  · exact ae_of_all _ (fun s => by
      simpa using mul_le_mul_of_nonneg_right (hAb s) (hKn s))

omit [DecidableEq Arm] [Nonempty Arm] in
theorem weightedSum_dirichlet (α : Arm → ℝ) (f : (U → Arm) → ℝ)
    (hI : ∀ A : U → Arm,
      Integrable (fun s => categoricalMass (p s) A * dirichletKernel α (p s)) ν) :
    weightedSum (dirichletAssignmentMass ν p α) f =
      (∫ s, weightedSum (categoricalMass (p s)) f * dirichletKernel α (p s) ∂ν) /
        dirichletNormalizer α := by
  unfold weightedSum dirichletAssignmentMass
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← integral_mul_const]
  rw [← integral_finsetSum Finset.univ (fun A _ => (hI A).mul_const (f A))]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with s
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A _
  ring

theorem dirichlet_assignment_marginal
    (hp : ∀ s a, 0 < p s a) (hsum : ∀ s, ∑ a : Arm, p s a = 1)
    (hZ : HasDirichletNormalization ν p) (α : Arm → ℝ) (hα : ∀ a, 0 < α a)
    (hI : ∀ A : U → Arm,
      Integrable (fun s => categoricalMass (p s) A * dirichletKernel α (p s)) ν)
    (i : U) (m : Arm) :
    marginalMass (dirichletAssignmentMass ν p α) i m = α m / (∑ a : Arm, α a) := by
  unfold marginalMass
  rw [weightedSum_dirichlet ν p α _ hI]
  have h (s : S) := categorical_marginal (p s) (hsum s) i m
  simp_rw [show ∀ s, weightedSum (categoricalMass (p s))
    (fun A : U → Arm => armIndicator (A i) m) = p s m from h]
  exact dirichlet_first_moment ν p hp hZ α hα m

/-- The posterior vector mean and the focal contribution jointly yield Proposition 2. -/
theorem dirichlet_conditional_exposure [Nonempty U]
    (hp : ∀ s a, 0 < p s a) (hsum : ∀ s, ∑ a : Arm, p s a = 1)
    (hZ : HasDirichletNormalization ν p) (α : Arm → ℝ) (hα : ∀ a, 0 < α a)
    (hI : ∀ A : U → Arm,
      Integrable (fun s => categoricalMass (p s) A * dirichletKernel α (p s)) ν)
    (i : U) (m ℓ : Arm) :
    conditionalExposure (dirichletAssignmentMass ν p α) i m ℓ =
      armIndicator m ℓ / (Fintype.card U : ℝ) +
        ((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ) *
          ((α ℓ + armIndicator ℓ m) / ((∑ a : Arm, α a) + 1)) := by
  let Z := dirichletNormalizer α
  let b := ∫ s, p s m * p s ℓ * dirichletKernel α (p s) ∂ν
  have hm : 0 < marginalMass (dirichletAssignmentMass ν p α) i m := by
    rw [dirichlet_assignment_marginal ν p hp hsum hZ α hα hI]
    exact div_pos (hα m) (positive_shape_sum α hα)
  have hpair (r : U) (hir : i ≠ r) :
      pairMass (dirichletAssignmentMass ν p α) i r m ℓ = b / Z := by
    unfold pairMass
    rw [weightedSum_dirichlet ν p α _ hI]
    have h (s : S) := categorical_pair (p s) (hsum s) i r hir m ℓ
    simp_rw [show ∀ s, weightedSum (categoricalMass (p s))
      (fun A : U → Arm => armIndicator (A i) m * armIndicator (A r) ℓ) =
        p s m * p s ℓ from h]
    rfl
  rw [conditionalExposure_from_pair_masses _ i m ℓ (b / Z) hm hpair]
  congr 1
  congr 1
  have hmar : marginalMass (dirichletAssignmentMass ν p α) i m =
      (∫ s, p s m * dirichletKernel α (p s) ∂ν) / Z := by
    rw [dirichlet_assignment_marginal ν p hp hsum hZ α hα hI]
    exact (dirichlet_first_moment ν p hp hZ α hα m).symm
  rw [hmar, div_div_div_cancel_right₀ (ne_of_gt (dirichletNormalizer_positive α hα))]
  exact dirichlet_posterior_mean ν p hp hZ α hα m ℓ

/-- Balanced specialization, with `Fintype.card Arm = M + 1`. -/
theorem balanced_dirichlet_conditional_exposure [Nonempty U]
    (hp : ∀ s a, 0 < p s a) (hsum : ∀ s, ∑ a : Arm, p s a = 1)
    (hZ : HasDirichletNormalization ν p) (α : ℝ) (hα : 0 < α)
    (hI : ∀ A : U → Arm,
      Integrable (fun s => categoricalMass (p s) A * dirichletKernel (fun _ => α) (p s)) ν)
    (i : U) (m ℓ : Arm) :
    conditionalExposure (dirichletAssignmentMass ν p (fun _ => α)) i m ℓ =
      armIndicator m ℓ / (Fintype.card U : ℝ) +
        ((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ) *
          ((α + armIndicator m ℓ) / ((Fintype.card Arm : ℝ) * α + 1)) := by
  rw [dirichlet_conditional_exposure ν p hp hsum hZ (fun _ => α) (fun _ => hα) hI]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h : m = ℓ
  · subst ℓ
    rfl
  · simp [armIndicator, h, Ne.symm h]

/-- Proposition 2 with integrability derived from the simplex bounds. -/
theorem balanced_dirichlet_exposure_from_normalization [Nonempty U]
    (hP : ∀ a, Measurable (fun s => p s a))
    (hp : ∀ s a, 0 < p s a) (hsum : ∀ s, ∑ a : Arm, p s a = 1)
    (hZ : HasDirichletNormalization ν p) (α : ℝ) (hα : 0 < α)
    (i : U) (m ℓ : Arm) :
    conditionalExposure (dirichletAssignmentMass ν p (fun _ => α)) i m ℓ =
      armIndicator m ℓ / (Fintype.card U : ℝ) +
        ((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ) *
          ((α + armIndicator m ℓ) / ((Fintype.card Arm : ℝ) * α + 1)) :=
  balanced_dirichlet_conditional_exposure ν p hp hsum hZ α hα
    (dirichlet_assignment_integrable ν p hP hp hsum hZ (fun _ => α) (fun _ => hα)) i m ℓ

omit [DecidableEq Arm] in
theorem dirichlet_assignment_mass_sum
    (hP : ∀ a, Measurable (fun s => p s a))
    (hp : ∀ s a, 0 < p s a) (hsum : ∀ s, ∑ a : Arm, p s a = 1)
    (hZ : HasDirichletNormalization ν p) (α : Arm → ℝ) (hα : ∀ a, 0 < α a) :
    (∑ A : U → Arm, dirichletAssignmentMass ν p α A) = 1 := by
  have hI := dirichlet_assignment_integrable (U := U) ν p hP hp hsum hZ α hα
  have h := weightedSum_dirichlet ν p α (fun _ : U → Arm => 1) hI
  have hcat (s : S) : weightedSum (categoricalMass (p s)) (fun _ : U → Arm => 1) = 1 := by
    simpa [weightedSum] using categorical_mass_sum (p s) (hsum s)
  simp_rw [hcat, one_mul] at h
  rw [hZ α hα, div_self (ne_of_gt (dirichletNormalizer_positive α hα))] at h
  simpa [weightedSum] using h

omit [DecidableEq U] [DecidableEq Arm] in
theorem dirichlet_assignment_mass_nonneg
    (hp : ∀ s a, 0 < p s a) (α : Arm → ℝ) (hα : ∀ a, 0 < α a) (A : U → Arm) :
    0 ≤ dirichletAssignmentMass ν p α A := by
  apply div_nonneg _ (le_of_lt (dirichletNormalizer_positive α hα))
  apply integral_nonneg
  intro s
  exact mul_nonneg (categorical_mass_nonneg _ (fun a => le_of_lt (hp s a)) A)
    (Finset.prod_nonneg (fun a _ => Real.rpow_nonneg (le_of_lt (hp s a)) _))

section Bias

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty U]

/-- Substituting the derived Dirichlet exposures gives the paper's model-limit bias. -/
theorem dirichlet_exposure_bias_from_normalization
    (p : S → Option I → ℝ)
    (hP : ∀ a, Measurable (fun s => p s a))
    (hp : ∀ s a, 0 < p s a) (hsum : ∀ s, ∑ a : Option I, p s a = 1)
    (hZ : HasDirichletNormalization ν p) (α : ℝ) (hα : 0 < α)
    (i : U) (m : I) (βm β0 : ℝ) (δm δ0 : I → ℝ) :
    let ρ := 1 / (((Fintype.card I : ℝ) + 1) * α + 1)
    exposureMeanContrast βm β0 δm δ0
      (fun ℓ => conditionalExposure (dirichletAssignmentMass ν p (fun _ => α)) i (some m) (some ℓ))
      (fun ℓ => conditionalExposure (dirichletAssignmentMass ν p (fun _ => α)) i none (some ℓ)) -
        linearGate βm β0 δm m =
      (((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ)) * (1 - ρ) *
        ((1 / ((Fintype.card I : ℝ) + 1)) * (∑ ℓ : I, (δm ℓ - δ0 ℓ)) - δm m) := by
  dsimp only
  let ρ : ℝ := 1 / (((Fintype.card I : ℝ) + 1) * α + 1)
  let h : ℝ := 1 / (Fintype.card U : ℝ) +
    ((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ) * ρ
  let w : ℝ := 1 / ((Fintype.card I : ℝ) + 1)
  have hN : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hKpos : (0 : ℝ) < (Fintype.card I : ℝ) + 1 := by positivity
  have hD : ((Fintype.card I : ℝ) + 1) * α + 1 ≠ 0 := by positivity
  have hexposure (a b : Option I) :
      conditionalExposure (dirichletAssignmentMass ν p (fun _ => α)) i a b =
        h * armIndicator a b + (1 - h) * w := by
    rw [balanced_dirichlet_exposure_from_normalization ν p hP hp hsum hZ α hα]
    simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one]
    exact balanced_exposure_as_icc _ _ α _ hN (ne_of_gt hKpos) hD
  have hqm : (fun ℓ : I => conditionalExposure
      (dirichletAssignmentMass ν p (fun _ => α)) i (some m) (some ℓ)) =
        balancedTreatedMoment h w m := by
    funext ℓ
    rw [hexposure]
    simp only [balancedTreatedMoment, armIndicator, Option.some.injEq]
    by_cases heq : m = ℓ
    · subst ℓ
      rfl
    · simp [heq, Ne.symm heq]
  have hq0 : (fun ℓ : I => conditionalExposure
      (dirichletAssignmentMass ν p (fun _ => α)) i none (some ℓ)) =
        balancedControlMoment h w := by
    funext ℓ
    rw [hexposure]
    simp [balancedControlMoment, armIndicator]
  rw [intercepts_cancel, hqm, hq0]
  exact balanced_bias_formula δm δ0 (Fintype.card U) Fintype.card_pos ρ m

end Bias

end HomogeneousPolicy
