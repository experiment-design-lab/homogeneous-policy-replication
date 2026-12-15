module

public import HomogeneousPolicy.FiniteExpectation

/-!
# The conditional-on-sample part of Proposition 1

An allocation template specifies the fixed numbers of cluster slots in every arm.
A uniformly random permutation of the slots assigns arms to the actual clusters.
The marginal inclusion probabilities are derived from the permutation law.
They are not supplied as assumptions to the final theorem.

The potential-outcome schedule is fixed throughout this file.
Superpopulation sampling and unequal cluster sizes are not covered by this theorem.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace HomogeneousPolicy

universe u v w

variable {C : Type u} {U : Type v} {Arm : Type w}

/-- Assign each cluster the arm in its permuted template slot. -/
def shuffled (template : C → Arm) (σ : Equiv.Perm C) : C → Arm :=
  fun j => template (σ j)

theorem shuffled_armCount [Fintype C] [DecidableEq Arm]
    (template : C → Arm) (σ : Equiv.Perm C) (a : Arm) :
    armCount (shuffled template σ) a = armCount template a := by
  exact Equiv.sum_comp σ (fun j => armIndicator (template j) a)

theorem shuffled_marginal [Fintype C] [DecidableEq C] [Nonempty C] [DecidableEq Arm]
    (template : C → Arm) (a : Arm) (j : C) :
    average (fun σ : Equiv.Perm C => armIndicator (shuffled template σ j) a) =
      armCount template a / (Fintype.card C : ℝ) := by
  exact average_perm_apply (fun k => armIndicator (template k) a) j

/-- Positive slot counts and nonempty clusters make the unit-level denominator positive. -/
theorem shuffled_unit_denominator_pos
    [Fintype C] [Fintype U] [Nonempty U] [DecidableEq Arm]
    (template : C → Arm) (σ : Equiv.Perm C) (a : Arm)
    (ha : 0 < armCount template a) :
    0 < (∑ j : C, ∑ _i : U, if shuffled template σ j = a then (1 : ℝ) else 0) := by
  change 0 < ∑ j : C, ∑ _i : U, armIndicator (shuffled template σ j) a
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  change 0 < (Fintype.card U : ℝ) * armCount (shuffled template σ) a
  rw [shuffled_armCount]
  have hU : (0 : ℝ) < (Fintype.card U : ℝ) := by
    exact_mod_cast Fintype.card_pos
  exact mul_pos hU ha

/-- An arm's sample mean is unbiased for its full-sample uniform-policy mean. -/
theorem complete_randomization_armMean_unbiased
    [Fintype C] [DecidableEq C] [Nonempty C] [Fintype U] [DecidableEq Arm]
    (Y : PotentialOutcomes C U Arm) (template : C → Arm) (a : Arm)
    (ha : 0 < armCount template a) :
    average (fun σ : Equiv.Perm C => clusterArmMean Y (shuffled template σ) a) =
      average (fun j : C => clusterMean Y a j) := by
  simp only [clusterArmMean, shuffled_armCount]
  rw [average_div_const, average_sum]
  simp_rw [average_mul_const, shuffled_marginal]
  rw [← Finset.mul_sum]
  unfold average
  have hC : (Fintype.card C : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [ne_of_gt ha, hC]

/-- Proposition 1's design expectation, for the actual pooled unit DM estimator. -/
theorem complete_randomization_unitDM_unbiased
    [Fintype C] [DecidableEq C] [Nonempty C] [Fintype U] [Nonempty U]
    [DecidableEq Arm]
    (Y : PotentialOutcomes C U Arm) (template : C → Arm) (m control : Arm)
    (hm : 0 < armCount template m) (hc : 0 < armCount template control) :
    average (fun σ : Equiv.Perm C => unitDM Y (shuffled template σ) m control) =
      sampleGate Y m control := by
  simp_rw [unitDM_eq_clusterDM, clusterDM]
  rw [average_sub, complete_randomization_armMean_unbiased Y template m hm,
    complete_randomization_armMean_unbiased Y template control hc]
  exact (average_sub (fun j => clusterMean Y m j) (fun j => clusterMean Y control j)).symm

/-- The same conclusion written as the paper's equally weighted average over all units. -/
theorem complete_randomization_unitDM_unbiased_pooled
    [Fintype C] [DecidableEq C] [Nonempty C] [Fintype U] [Nonempty U]
    [DecidableEq Arm]
    (Y : PotentialOutcomes C U Arm) (template : C → Arm) (m control : Arm)
    (hm : 0 < armCount template m) (hc : 0 < armCount template control) :
    average (fun σ : Equiv.Perm C => unitDM Y (shuffled template σ) m control) =
      pooledGate Y m control := by
  rw [complete_randomization_unitDM_unbiased Y template m control hm hc,
    sampleGate_eq_pooledGate]

end HomogeneousPolicy
