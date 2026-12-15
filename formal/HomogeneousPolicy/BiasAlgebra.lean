module

public import HomogeneousPolicy.FiniteExpectation

/-!
# Algebra behind the explicit DM bias formula

The index type `I` contains the non-control arms; control is separate.
The supplied moment functions have the balanced form used in the manuscript.
This file proves the subsequent algebra and intercept cancellation.
It does not establish Dirichlet conjugacy, a law of large numbers, or finite-sample bias.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace HomogeneousPolicy

universe u

variable {I : Type u} [Fintype I]

def exposureMeanContrast (βm β0 : ℝ) (δm δ0 qm q0 : I → ℝ) : ℝ :=
  (βm + ∑ ℓ : I, δm ℓ * qm ℓ) - (β0 + ∑ ℓ : I, δ0 ℓ * q0 ℓ)

def linearGate (βm β0 : ℝ) (δm : I → ℝ) (m : I) : ℝ := βm + δm m - β0

def momentBias (δm δ0 qm q0 : I → ℝ) (m : I) : ℝ :=
  (∑ ℓ : I, δm ℓ * qm ℓ) - (∑ ℓ : I, δ0 ℓ * q0 ℓ) - δm m

theorem intercepts_cancel (βm β0 : ℝ) (δm δ0 qm q0 : I → ℝ) (m : I) :
    exposureMeanContrast βm β0 δm δ0 qm q0 - linearGate βm β0 δm m =
      momentBias δm δ0 qm q0 m := by
  unfold exposureMeanContrast linearGate momentBias
  ring

def balancedTreatedMoment [DecidableEq I] (h w : ℝ) (m ℓ : I) : ℝ :=
  h * (if ℓ = m then 1 else 0) + (1 - h) * w

def balancedControlMoment (h w : ℝ) (_ℓ : I) : ℝ := (1 - h) * w

theorem weighted_treated_moments [DecidableEq I] (δm : I → ℝ) (h w : ℝ) (m : I) :
    (∑ ℓ : I, δm ℓ * balancedTreatedMoment h w m ℓ) =
      h * δm m + ((1 - h) * w) * (∑ ℓ : I, δm ℓ) := by
  calc
    (∑ ℓ : I, δm ℓ * balancedTreatedMoment h w m ℓ) =
        ∑ ℓ : I, (h * (if ℓ = m then δm ℓ else 0) + ((1 - h) * w) * δm ℓ) := by
      apply Finset.sum_congr rfl
      intro ℓ _
      by_cases hℓ : ℓ = m <;> simp [balancedTreatedMoment, hℓ] <;> ring
    _ = h * δm m + ((1 - h) * w) * (∑ ℓ : I, δm ℓ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp

theorem weighted_control_moments (δ0 : I → ℝ) (h w : ℝ) :
    (∑ ℓ : I, δ0 ℓ * balancedControlMoment h w ℓ) =
      ((1 - h) * w) * (∑ ℓ : I, δ0 ℓ) := by
  unfold balancedControlMoment
  rw [← Finset.sum_mul, mul_comm]

theorem momentBias_from_balanced_moments [DecidableEq I]
    (δm δ0 : I → ℝ) (h w : ℝ) (m : I) :
    momentBias δm δ0 (balancedTreatedMoment h w m) (balancedControlMoment h w) m =
      (1 - h) * (w * (∑ ℓ : I, (δm ℓ - δ0 ℓ)) - δm m) := by
  unfold momentBias
  rw [weighted_treated_moments, weighted_control_moments, Finset.sum_sub_distrib]
  ring

theorem mixing_factor (n ρ : ℝ) (hn : n ≠ 0) :
    1 - (1 / n + (n - 1) / n * ρ) = (n - 1) / n * (1 - ρ) := by
  field_simp [hn]
  ring

/-- The displayed DM bias algebra (`eq:dm-bias`), conditional on the displayed balanced moment functions. -/
theorem balanced_bias_formula [DecidableEq I]
    (δm δ0 : I → ℝ) (N : ℕ) (hN : 0 < N) (ρ : ℝ) (m : I) :
    let h := 1 / (N : ℝ) + ((N : ℝ) - 1) / (N : ℝ) * ρ
    let w := 1 / ((Fintype.card I : ℝ) + 1)
    momentBias δm δ0 (balancedTreatedMoment h w m) (balancedControlMoment h w) m =
      (((N : ℝ) - 1) / (N : ℝ)) * (1 - ρ) *
        ((1 / ((Fintype.card I : ℝ) + 1)) * (∑ ℓ : I, (δm ℓ - δ0 ℓ)) - δm m) := by
  dsimp only
  rw [momentBias_from_balanced_moments]
  have hn : (N : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hN
  rw [mixing_factor (N : ℝ) ρ hn]

/-- The explicit conditional exposure moment has the ICC parameterization used for bias. -/
theorem balanced_exposure_as_icc (n k α x : ℝ) (hn : n ≠ 0) (hk : k ≠ 0)
    (hd : k * α + 1 ≠ 0) :
    x / n + (n - 1) / n * ((α + x) / (k * α + 1)) =
      (1 / n + (n - 1) / n * (1 / (k * α + 1))) * x +
        (1 - (1 / n + (n - 1) / n * (1 / (k * α + 1)))) * (1 / k) := by
  have hd' : 1 + k * α ≠ 0 := by simpa only [add_comm] using hd
  field_simp [hn, hk, hd, hd']
  field_simp [hd']
  ring

end HomogeneousPolicy
