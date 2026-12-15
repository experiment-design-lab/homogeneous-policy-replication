module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite-sample definitions for the partial-interference paper

`C` indexes clusters, `U` indexes the same finite set of units in every cluster,
and `Arm` indexes arms (the paper uses `Fin (M + 1)`).
Potential outcomes take the assignment vector of the focal cluster as input.
This encodes partial interference without imposing a linear exposure model.
All quantities in this file condition on a fixed sample of potential outcomes.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace HomogeneousPolicy

universe u v w

/-- An arm for each unit in each cluster. -/
abbrev Assignment (C : Type u) (U : Type v) (Arm : Type w) := C → U → Arm

/-- Local assignment inputs impose partial interference as a model restriction. -/
abbrev PotentialOutcomes (C : Type u) (U : Type v) (Arm : Type w) :=
  C → U → (U → Arm) → ℝ

variable {C : Type u} {U : Type v} {Arm : Type w}

/-- Consistency, using the local potential-outcome schedule. -/
def observedOutcome (Y : PotentialOutcomes C U Arm) (A : Assignment C U Arm)
    (j : C) (i : U) : ℝ := Y j i (A j)

/-- Assignments outside the focal cluster do not affect its observed outcome. -/
theorem partial_interference (Y : PotentialOutcomes C U Arm)
    (A B : Assignment C U Arm) (j : C) (i : U) (h : A j = B j) :
    observedOutcome Y A j i = observedOutcome Y B j i := by
  simp only [observedOutcome, h]

/-- Potential outcome when every unit in the focal cluster receives arm `a`. -/
def uniformPotential (Y : PotentialOutcomes C U Arm) (a : Arm) (j : C) (i : U) : ℝ :=
  Y j i (fun _ => a)

/-- Observed outcome under cluster-uniform assignment `T`. -/
def uniformObserved (Y : PotentialOutcomes C U Arm) (T : C → Arm)
    (j : C) (i : U) : ℝ := uniformPotential Y (T j) j i

/-- Mean potential outcome in a cluster under a uniform arm policy. -/
def clusterMean [Fintype U] (Y : PotentialOutcomes C U Arm) (a : Arm) (j : C) : ℝ :=
  (∑ i : U, uniformPotential Y a j i) / (Fintype.card U : ℝ)

/-- The conditional-on-sample GATE; the superpopulation expectation is a later step. -/
def sampleGate [Fintype C] [Fintype U] (Y : PotentialOutcomes C U Arm)
    (m control : Arm) : ℝ :=
  (∑ j : C, (clusterMean Y m j - clusterMean Y control j)) / (Fintype.card C : ℝ)

/-- The unit-weighted definition under equal cluster size. -/
def pooledGate [Fintype C] [Fintype U] (Y : PotentialOutcomes C U Arm)
    (m control : Arm) : ℝ :=
  (∑ j : C, ∑ i : U, (uniformPotential Y m j i - uniformPotential Y control j i)) /
    ((Fintype.card C : ℝ) * (Fintype.card U : ℝ))

theorem sampleGate_eq_pooledGate [Fintype C] [Fintype U]
    (Y : PotentialOutcomes C U Arm) (m control : Arm) :
    sampleGate Y m control = pooledGate Y m control := by
  unfold sampleGate pooledGate clusterMean
  simp_rw [← sub_div, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_div, div_div, mul_comm]

def armIndicator [DecidableEq Arm] (x a : Arm) : ℝ := if x = a then 1 else 0

/-- Real-valued count, expressed as a sum of zero-one indicators. -/
def armCount [Fintype C] [DecidableEq Arm] (T : C → Arm) (a : Arm) : ℝ :=
  ∑ j : C, armIndicator (T j) a

/-- Cluster-average form of the observed mean in an arm. -/
def clusterArmMean [Fintype C] [Fintype U] [DecidableEq Arm]
    (Y : PotentialOutcomes C U Arm) (T : C → Arm) (a : Arm) : ℝ :=
  (∑ j : C, armIndicator (T j) a * clusterMean Y a j) / armCount T a

/-- The paper's pooled unit mean under cluster-uniform assignment. -/
def unitArmMean [Fintype C] [Fintype U] [DecidableEq Arm]
    (Y : PotentialOutcomes C U Arm) (T : C → Arm) (a : Arm) : ℝ :=
  (∑ j : C, ∑ i : U, if T j = a then uniformObserved Y T j i else 0) /
    (∑ j : C, ∑ _i : U, if T j = a then (1 : ℝ) else 0)

theorem selected_observation [DecidableEq Arm] (Y : PotentialOutcomes C U Arm)
    (T : C → Arm) (a : Arm) (j : C) (i : U) :
    (if T j = a then uniformObserved Y T j i else 0) =
      armIndicator (T j) a * uniformPotential Y a j i := by
  by_cases h : T j = a <;> simp [uniformObserved, armIndicator, h]

theorem unitArmMean_eq_clusterArmMean [Fintype C] [Fintype U] [DecidableEq Arm]
    (Y : PotentialOutcomes C U Arm) (T : C → Arm) (a : Arm) :
    unitArmMean Y T a = clusterArmMean Y T a := by
  unfold unitArmMean clusterArmMean clusterMean
  simp_rw [selected_observation]
  change (∑ j : C, ∑ i : U, armIndicator (T j) a * uniformPotential Y a j i) /
      (∑ j : C, ∑ _i : U, armIndicator (T j) a) =
    (∑ j : C, armIndicator (T j) a *
      ((∑ i : U, uniformPotential Y a j i) / (Fintype.card U : ℝ))) / armCount T a
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_div]
  rfl

/-- Pooled difference in observed unit means between the selected arm and control. -/
def unitDM [Fintype C] [Fintype U] [DecidableEq Arm]
    (Y : PotentialOutcomes C U Arm) (T : C → Arm) (m control : Arm) : ℝ :=
  unitArmMean Y T m - unitArmMean Y T control

/-- Difference in observed arm means after averaging within clusters. -/
def clusterDM [Fintype C] [Fintype U] [DecidableEq Arm]
    (Y : PotentialOutcomes C U Arm) (T : C → Arm) (m control : Arm) : ℝ :=
  clusterArmMean Y T m - clusterArmMean Y T control

theorem unitDM_eq_clusterDM [Fintype C] [Fintype U] [DecidableEq Arm]
    (Y : PotentialOutcomes C U Arm) (T : C → Arm) (m control : Arm) :
    unitDM Y T m control = clusterDM Y T m control := by
  simp only [unitDM, clusterDM, unitArmMean_eq_clusterArmMean]

end HomogeneousPolicy
