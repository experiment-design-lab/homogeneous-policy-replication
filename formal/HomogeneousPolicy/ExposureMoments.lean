module

public import HomogeneousPolicy.FiniteExpectation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Exposure moments from the categorical assignment law

Assignment masses are products of unit probabilities, mixed over library elements.
The focal unit is included in the realized exposure share.
The finite-library formulas use its actual vectors and deployment weights.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace HomogeneousPolicy

variable {U Arm K : Type*} [Fintype U] [Fintype Arm]
    [DecidableEq U] [DecidableEq Arm]

/-- Independent categorical assignments conditional on a probability vector. -/
def categoricalMass (π : Arm → ℝ) (A : U → Arm) : ℝ := ∏ i : U, π (A i)

def weightedSum {S : Type*} [Fintype S] (w : S → ℝ) (f : S → ℝ) : ℝ :=
  ∑ s : S, w s * f s

omit [DecidableEq Arm] in
theorem categorical_product_expectation (π : Arm → ℝ) (f : U → Arm → ℝ) :
    weightedSum (categoricalMass π) (fun A => ∏ i : U, f i (A i)) =
      ∏ i : U, ∑ a : Arm, π a * f i a := by
  unfold weightedSum categoricalMass
  simp_rw [← Finset.prod_mul_distrib]
  simpa using (Finset.prod_univ_sum (fun _ : U => (Finset.univ : Finset Arm))
    (fun i a => π a * f i a)).symm

omit [DecidableEq Arm] in
theorem categorical_mass_sum (π : Arm → ℝ) (hπ : ∑ a : Arm, π a = 1) :
    ∑ A : U → Arm, categoricalMass π A = 1 := by
  have h := categorical_product_expectation π (fun (_ : U) _ => 1)
  simpa [weightedSum, hπ] using h

omit [DecidableEq Arm] [Fintype Arm] [DecidableEq U] in
theorem categorical_mass_nonneg (π : Arm → ℝ) (hπ : ∀ a, 0 ≤ π a) (A : U → Arm) :
    0 ≤ categoricalMass π A :=
  Finset.prod_nonneg (fun i _ => hπ (A i))

/-- Probability mass for the focal unit's arm. -/
def marginalMass (w : (U → Arm) → ℝ) (i : U) (m : Arm) : ℝ :=
  weightedSum w (fun A => armIndicator (A i) m)

/-- Joint mass for two labeled units; the labels may coincide. -/
def pairMass (w : (U → Arm) → ℝ) (i r : U) (m ℓ : Arm) : ℝ :=
  weightedSum w (fun A => armIndicator (A i) m * armIndicator (A r) ℓ)

theorem categorical_marginal (π : Arm → ℝ) (hπ : ∑ a : Arm, π a = 1)
    (i : U) (m : Arm) : marginalMass (categoricalMass π) i m = π m := by
  have h := categorical_product_expectation π
    (fun k a => if k = i then armIndicator a m else 1)
  have hcoord (k : U) :
      (∑ a : Arm, π a * (if k = i then armIndicator a m else 1)) =
        if k = i then π m else 1 := by
    by_cases hk : k = i <;> simp [hk, armIndicator, hπ]
  simp_rw [hcoord] at h
  simpa [marginalMass, armIndicator] using h

theorem categorical_pair (π : Arm → ℝ) (hπ : ∑ a : Arm, π a = 1)
    (i r : U) (hir : i ≠ r) (m ℓ : Arm) :
    pairMass (categoricalMass π) i r m ℓ = π m * π ℓ := by
  have h := categorical_product_expectation π (fun k a =>
    (if k = i then armIndicator a m else 1) *
      (if k = r then armIndicator a ℓ else 1))
  have hcoord (k : U) :
      (∑ a : Arm, π a * ((if k = i then armIndicator a m else 1) *
        (if k = r then armIndicator a ℓ else 1))) =
      (if k = i then π m else 1) * (if k = r then π ℓ else 1) := by
    by_cases hi : k = i
    · subst k
      simp [hir, armIndicator]
    · by_cases hr : k = r
      · subst k
        simp [hi, armIndicator]
      · simp [hi, hr, hπ]
  simp_rw [hcoord] at h
  simp_rw [Finset.prod_mul_distrib] at h
  simpa only [pairMass, Finset.prod_ite_eq', Finset.mem_univ, ite_true] using h

/-- A finite library with its deployment weights, before conditioning on any arm. -/
def libraryMass [Fintype K] (weights : K → ℝ) (π : K → Arm → ℝ) (A : U → Arm) : ℝ :=
  ∑ k : K, weights k * categoricalMass (π k) A

omit [DecidableEq Arm] in
theorem weightedSum_library [Fintype K] (weights : K → ℝ) (π : K → Arm → ℝ)
    (f : (U → Arm) → ℝ) :
    weightedSum (libraryMass weights π) f =
      ∑ k : K, weights k * weightedSum (categoricalMass (π k)) f := by
  unfold weightedSum libraryMass
  simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem library_marginal [Fintype K] (weights : K → ℝ) (π : K → Arm → ℝ)
    (hπ : ∀ k, ∑ a : Arm, π k a = 1) (i : U) (m : Arm) :
    marginalMass (libraryMass weights π) i m = ∑ k : K, weights k * π k m := by
  unfold marginalMass
  rw [weightedSum_library]
  apply Finset.sum_congr rfl
  intro k _
  change weights k * marginalMass (categoricalMass (π k)) i m = _
  rw [categorical_marginal _ (hπ k)]

theorem library_pair [Fintype K] (weights : K → ℝ) (π : K → Arm → ℝ)
    (hπ : ∀ k, ∑ a : Arm, π k a = 1) (i r : U) (hir : i ≠ r) (m ℓ : Arm) :
    pairMass (libraryMass weights π) i r m ℓ = ∑ k : K, weights k * (π k m * π k ℓ) := by
  unfold pairMass
  rw [weightedSum_library]
  apply Finset.sum_congr rfl
  intro k _
  change weights k * pairMass (categoricalMass (π k)) i r m ℓ = _
  rw [categorical_pair _ (hπ k) i r hir]

omit [DecidableEq Arm] in
theorem library_mass_sum [Fintype K] (weights : K → ℝ) (π : K → Arm → ℝ)
    (hw : ∑ k : K, weights k = 1) (hπ : ∀ k, ∑ a : Arm, π k a = 1) :
    ∑ A : U → Arm, libraryMass weights π A = 1 := by
  unfold libraryMass
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, categorical_mass_sum _ (hπ _), mul_one]
  exact hw

omit [DecidableEq Arm] [Fintype Arm] [DecidableEq U] in
theorem library_mass_nonneg [Fintype K] (weights : K → ℝ) (π : K → Arm → ℝ)
    (hw : ∀ k, 0 ≤ weights k) (hπ : ∀ k a, 0 ≤ π k a) (A : U → Arm) :
    0 ≤ libraryMass weights π A :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (hw k) (categorical_mass_nonneg _ (hπ k) A))

/-- The realized share includes the focal unit. -/
def realizedShare (A : U → Arm) (ℓ : Arm) : ℝ :=
  (∑ r : U, armIndicator (A r) ℓ) / (Fintype.card U : ℝ)

/-- Conditional mean under a finite assignment law, when its arm marginal is positive. -/
def conditionalExposure (w : (U → Arm) → ℝ) (i : U) (m ℓ : Arm) : ℝ :=
  weightedSum w (fun A => armIndicator (A i) m * realizedShare A ℓ) / marginalMass w i m

theorem pairMass_self (w : (U → Arm) → ℝ) (i : U) (m ℓ : Arm) :
    pairMass w i i m ℓ = armIndicator m ℓ * marginalMass w i m := by
  unfold pairMass marginalMass weightedSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hi : A i = m <;> simp [armIndicator, hi, mul_comm]

theorem conditionalExposure_from_pair_masses [Nonempty U]
    (w : (U → Arm) → ℝ) (i : U) (m ℓ : Arm) (q : ℝ)
    (hm : 0 < marginalMass w i m)
    (hp : ∀ r, i ≠ r → pairMass w i r m ℓ = q) :
    conditionalExposure w i m ℓ =
      armIndicator m ℓ / (Fintype.card U : ℝ) +
        ((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ) * (q / marginalMass w i m) := by
  have hsum : (∑ r : U, pairMass w i r m ℓ) =
      armIndicator m ℓ * marginalMass w i m + ((Fintype.card U : ℝ) - 1) * q := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), pairMass_self]
    congr 1
    calc
      (∑ r ∈ Finset.univ.erase i, pairMass w i r m ℓ) =
          ∑ _r ∈ Finset.univ.erase i, q := by
        apply Finset.sum_congr rfl
        intro r hr
        exact hp r (Ne.symm (Finset.mem_erase.mp hr).1)
      _ = ((Fintype.card U : ℝ) - 1) * q := by
        simp only [Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        rw [Nat.cast_sub (Nat.succ_le_iff.mpr Fintype.card_pos), Nat.cast_one]
  have hnum : weightedSum w (fun A => armIndicator (A i) m * realizedShare A ℓ) =
      (∑ r : U, pairMass w i r m ℓ) / (Fintype.card U : ℝ) := by
    unfold weightedSum realizedShare pairMass
    simp_rw [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm]
    rfl
  unfold conditionalExposure
  rw [hnum, hsum]
  have hN : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [ne_of_gt hm, hN]

/-- Exact exposure moments for the deployed finite library, with its actual weights. -/
theorem library_conditional_exposure [Fintype K] [Nonempty U]
    (weights : K → ℝ) (π : K → Arm → ℝ)
    (hπ : ∀ k, ∑ a : Arm, π k a = 1) (i : U) (m ℓ : Arm)
    (hm : 0 < ∑ k : K, weights k * π k m) :
    conditionalExposure (libraryMass weights π) i m ℓ =
      armIndicator m ℓ / (Fintype.card U : ℝ) +
        ((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ) *
          ((∑ k : K, weights k * (π k m * π k ℓ)) / (∑ k : K, weights k * π k m)) := by
  have hm' : 0 < marginalMass (libraryMass weights π) i m := by
    rwa [library_marginal weights π hπ]
  rw [conditionalExposure_from_pair_masses _ i m ℓ _ hm'
    (fun r hir => library_pair weights π hπ i r hir m ℓ), library_marginal weights π hπ]

section Mixture

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (π : Ω → Arm → ℝ)

/-- Assignment masses under a general probability-vector mixing measure. -/
def mixtureMass (A : U → Arm) : ℝ := ∫ ω, categoricalMass (π ω) A ∂μ

omit [DecidableEq Arm] in
theorem weightedSum_mixture (f : (U → Arm) → ℝ)
    (hI : ∀ A : U → Arm, Integrable (fun ω => categoricalMass (π ω) A) μ) :
    weightedSum (mixtureMass μ π) f =
      ∫ ω, weightedSum (categoricalMass (π ω)) f ∂μ := by
  unfold weightedSum mixtureMass
  simp_rw [← integral_mul_const]
  exact (integral_finsetSum Finset.univ (fun A _ => (hI A).mul_const (f A))).symm

theorem mixture_marginal (hπ : ∀ ω, ∑ a : Arm, π ω a = 1)
    (hI : ∀ A : U → Arm, Integrable (fun ω => categoricalMass (π ω) A) μ)
    (i : U) (m : Arm) :
    marginalMass (mixtureMass μ π) i m = ∫ ω, π ω m ∂μ := by
  unfold marginalMass
  rw [weightedSum_mixture μ π _ hI]
  have h (ω : Ω) := categorical_marginal (π ω) (hπ ω) i m
  simp_rw [show ∀ ω, weightedSum (categoricalMass (π ω))
    (fun A : U → Arm => armIndicator (A i) m) = π ω m from h]

theorem mixture_pair (hπ : ∀ ω, ∑ a : Arm, π ω a = 1)
    (hI : ∀ A : U → Arm, Integrable (fun ω => categoricalMass (π ω) A) μ)
    (i r : U) (hir : i ≠ r) (m ℓ : Arm) :
    pairMass (mixtureMass μ π) i r m ℓ = ∫ ω, π ω m * π ω ℓ ∂μ := by
  unfold pairMass
  rw [weightedSum_mixture μ π _ hI]
  have h (ω : Ω) := categorical_pair (π ω) (hπ ω) i r hir m ℓ
  simp_rw [show ∀ ω, weightedSum (categoricalMass (π ω))
    (fun A : U → Arm => armIndicator (A i) m * armIndicator (A r) ℓ) =
      π ω m * π ω ℓ from h]

/-- The conditional exposure formula follows from first and second mixing moments. -/
theorem mixture_conditional_exposure [Nonempty U]
    (hπ : ∀ ω, ∑ a : Arm, π ω a = 1)
    (hI : ∀ A : U → Arm, Integrable (fun ω => categoricalMass (π ω) A) μ)
    (i : U) (m ℓ : Arm) (hm : 0 < ∫ ω, π ω m ∂μ) :
    conditionalExposure (mixtureMass μ π) i m ℓ =
      armIndicator m ℓ / (Fintype.card U : ℝ) +
        ((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ) *
          ((∫ ω, π ω m * π ω ℓ ∂μ) / (∫ ω, π ω m ∂μ)) := by
  have hm' : 0 < marginalMass (mixtureMass μ π) i m := by
    rwa [mixture_marginal μ π hπ hI]
  rw [conditionalExposure_from_pair_masses _ i m ℓ _ hm'
    (fun r hir => mixture_pair μ π hπ hI i r hir m ℓ), mixture_marginal μ π hπ hI]

end Mixture

end HomogeneousPolicy
