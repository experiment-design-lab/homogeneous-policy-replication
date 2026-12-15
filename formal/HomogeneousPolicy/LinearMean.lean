module

public import HomogeneousPolicy.RatioLimit
public import HomogeneousPolicy.Basic

/-!
# From the linear conditional mean to the pooled DM probability limit

Within-cluster assignment can be dependent.
The residual restriction is a zero selected first moment for each unit.
Common arm marginals and exposure moments are imposed within a cluster, not outcome independence.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Topology Function
open MeasureTheory ProbabilityTheory Filter

namespace HomogeneousPolicy

variable {S U Arm L : Type*} [MeasurableSpace S] [Fintype U] [Fintype L]
    [DecidableEq Arm] {ν : Measure S}

def outcomeTotal (A : S → U → Arm) (Y : S → U → ℝ) (a : Arm) (s : S) : ℝ :=
  ∑ i : U, armIndicator (A s i) a * Y s i

def countTotal (A : S → U → Arm) (a : Arm) (s : S) : ℝ :=
  ∑ i : U, armIndicator (A s i) a

def modelResidual (A : S → U → Arm) (Y : S → U → ℝ) (p : S → L → ℝ)
    (β : Arm → ℝ) (δ : Arm → L → ℝ) (i : U) (s : S) : ℝ :=
  Y s i - β (A s i) - ∑ ℓ : L, δ (A s i) ℓ * p s ℓ

def selectedLinear (A : S → U → Arm) (p : S → L → ℝ)
    (β : Arm → ℝ) (δ : Arm → L → ℝ) (a : Arm) (i : U) (s : S) : ℝ :=
  β a * armIndicator (A s i) a +
    ∑ ℓ : L, δ a ℓ * (armIndicator (A s i) a * p s ℓ)

omit [MeasurableSpace S] [Fintype U] in
theorem selected_linear_identity
    (A : S → U → Arm) (Y : S → U → ℝ) (p : S → L → ℝ)
    (β : Arm → ℝ) (δ : Arm → L → ℝ) (a : Arm) (i : U) (s : S) :
    armIndicator (A s i) a * Y s i - selectedLinear A p β δ a i s =
      armIndicator (A s i) a * modelResidual A Y p β δ i s := by
  by_cases h : A s i = a
  · simp [selectedLinear, modelResidual, armIndicator, h]
    ring
  · simp [selectedLinear, modelResidual, armIndicator, h]

omit [Fintype U] in
theorem linear_selected_integral
    (A : S → U → Arm) (Y : S → U → ℝ) (p : S → L → ℝ)
    (β : Arm → ℝ) (δ : Arm → L → ℝ) (a : Arm) (i : U)
    (hI : Integrable (fun s => armIndicator (A s i) a) ν)
    (hY : Integrable (fun s => armIndicator (A s i) a * Y s i) ν)
    (hp : ∀ ℓ, Integrable (fun s => armIndicator (A s i) a * p s ℓ) ν)
    (hzero : (∫ s, armIndicator (A s i) a * modelResidual A Y p β δ i s ∂ν) = 0) :
    (∫ s, armIndicator (A s i) a * Y s i ∂ν) =
      β a * (∫ s, armIndicator (A s i) a ∂ν) +
        ∑ ℓ : L, δ a ℓ * (∫ s, armIndicator (A s i) a * p s ℓ ∂ν) := by
  have hlin : Integrable (selectedLinear A p β δ a i) ν :=
    (hI.const_mul (β a)).add (integrable_finsetSum Finset.univ
      (fun ℓ _ => (hp ℓ).const_mul (δ a ℓ)))
  have hz : (∫ s, armIndicator (A s i) a * Y s i - selectedLinear A p β δ a i s ∂ν) = 0 := by
    simp_rw [selected_linear_identity]
    exact hzero
  rw [integral_sub hY hlin] at hz
  rw [sub_eq_zero] at hz
  rw [hz]
  unfold selectedLinear
  rw [integral_add (hI.const_mul (β a)) (integrable_finsetSum Finset.univ
    (fun ℓ _ => (hp ℓ).const_mul (δ a ℓ))), integral_const_mul,
    integral_finsetSum Finset.univ (fun ℓ _ => (hp ℓ).const_mul (δ a ℓ))]
  simp_rw [integral_const_mul]

/-- The cluster-total expectation ratio equals the conditional exposure-mean expression. -/
theorem linear_arm_total_ratio [Nonempty U]
    (A : S → U → Arm) (Y : S → U → ℝ) (p : S → L → ℝ)
    (β : Arm → ℝ) (δ : Arm → L → ℝ) (a : Arm) (r : ℝ) (q : L → ℝ)
    (hr : 0 < r)
    (hI : ∀ i, Integrable (fun s => armIndicator (A s i) a) ν)
    (hY : ∀ i, Integrable (fun s => armIndicator (A s i) a * Y s i) ν)
    (hp : ∀ i ℓ, Integrable (fun s => armIndicator (A s i) a * p s ℓ) ν)
    (hzero : ∀ i, (∫ s, armIndicator (A s i) a * modelResidual A Y p β δ i s ∂ν) = 0)
    (hmarg : ∀ i, (∫ s, armIndicator (A s i) a ∂ν) = r)
    (hjoint : ∀ i ℓ, (∫ s, armIndicator (A s i) a * p s ℓ ∂ν) = r * q ℓ) :
    (∫ s, outcomeTotal A Y a s ∂ν) / (∫ s, countTotal A a s ∂ν) =
      β a + ∑ ℓ : L, δ a ℓ * q ℓ := by
  have hmean (i : U) : (∫ s, armIndicator (A s i) a * Y s i ∂ν) =
      r * (β a + ∑ ℓ : L, δ a ℓ * q ℓ) := by
    rw [linear_selected_integral A Y p β δ a i (hI i) (hY i) (hp i) (hzero i)]
    simp_rw [hmarg, hjoint, mul_left_comm (δ a _) r]
    rw [← Finset.mul_sum]
    ring
  unfold outcomeTotal countTotal
  rw [integral_finsetSum Finset.univ (fun i _ => hY i),
    integral_finsetSum Finset.univ (fun i _ => hI i)]
  simp_rw [hmean, hmarg]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [hN, ne_of_gt hr]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The DM probability limit (`eq:dm-expectation`), with the linear model and exposure moments linked to the actual totals. -/
theorem linear_pooledDM_probability_limit [Nonempty U]
    (X : ℕ → Ω → S) (A : S → U → Arm) (Y : S → U → ℝ) (p : S → L → ℝ)
    (β : Arm → ℝ) (δ : Arm → L → ℝ) (m control : Arm)
    (r : Arm → ℝ) (q : Arm → L → ℝ)
    (hTU : ∀ a, Measurable (outcomeTotal A Y a))
    (hTC : ∀ a, Measurable (countTotal A a))
    (hlaw : ∀ j, IdentDistrib (X j) id μ ν)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hr : ∀ a, 0 < r a)
    (hI : ∀ a i, Integrable (fun s => armIndicator (A s i) a) ν)
    (hY : ∀ a i, Integrable (fun s => armIndicator (A s i) a * Y s i) ν)
    (hp : ∀ a i ℓ, Integrable (fun s => armIndicator (A s i) a * p s ℓ) ν)
    (hzero : ∀ a i, (∫ s, armIndicator (A s i) a * modelResidual A Y p β δ i s ∂ν) = 0)
    (hmarg : ∀ a i, (∫ s, armIndicator (A s i) a ∂ν) = r a)
    (hjoint : ∀ a i ℓ, (∫ s, armIndicator (A s i) a * p s ℓ ∂ν) = r a * q a ℓ) :
    TendstoInMeasure μ (pooledDM X (outcomeTotal A Y) (countTotal A) m control) atTop
      (fun _ => exposureMeanContrast (β m) (β control) (δ m) (δ control) (q m) (q control)) := by
  have hintU (a : Arm) : Integrable (outcomeTotal A Y a) ν :=
    integrable_finsetSum Finset.univ (fun i _ => hY a i)
  have hintC (a : Arm) : Integrable (countTotal A a) ν :=
    integrable_finsetSum Finset.univ (fun i _ => hI a i)
  have hcount (a : Arm) : (∫ s, countTotal A a s ∂ν) = (Fintype.card U : ℝ) * r a := by
    unfold countTotal
    rw [integral_finsetSum Finset.univ (fun i _ => hI a i)]
    simp_rw [hmarg]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpositive (a : Arm) : 0 < ∫ s, countTotal A a s ∂ν := by
    rw [hcount]
    have hN : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
    exact mul_pos hN (hr a)
  have hintUX (a : Arm) : Integrable (fun ω => outcomeTotal A Y a (X 0 ω)) μ :=
    ((hlaw 0).comp (hTU a)).integrable_iff.mpr (hintU a)
  have hintCX (a : Arm) : Integrable (fun ω => countTotal A a (X 0 ω)) μ :=
    ((hlaw 0).comp (hTC a)).integrable_iff.mpr (hintC a)
  have hULaw (a : Arm) : (∫ ω, outcomeTotal A Y a (X 0 ω) ∂μ) =
      ∫ s, outcomeTotal A Y a s ∂ν := by
    simpa only [Function.comp_apply, id_eq] using ((hlaw 0).comp (hTU a)).integral_eq
  have hCLaw (a : Arm) : (∫ ω, countTotal A a (X 0 ω) ∂μ) =
      ∫ s, countTotal A a s ∂ν := by
    simpa only [Function.comp_apply, id_eq] using ((hlaw 0).comp (hTC a)).integral_eq
  have hposX (a : Arm) : 0 < ∫ ω, countTotal A a (X 0 ω) ∂μ := by
    rw [hCLaw]
    exact hpositive a
  have hratio (a : Arm) :
      (∫ ω, outcomeTotal A Y a (X 0 ω) ∂μ) / (∫ ω, countTotal A a (X 0 ω) ∂μ) =
        β a + ∑ ℓ : L, δ a ℓ * q a ℓ := by
    rw [hULaw, hCLaw]
    exact linear_arm_total_ratio A Y p β δ a (r a) (q a) (hr a)
      (hI a) (hY a) (hp a) (hzero a) (hmarg a) (hjoint a)
  have hlimit := pooledDM_probability_limit X (outcomeTotal A Y) (countTotal A) m control
    hTU hTC hintUX hintCX hindep (fun j => (hlaw j).trans (hlaw 0).symm) hposX
  simp_rw [hratio] at hlimit
  exact hlimit

end HomogeneousPolicy
