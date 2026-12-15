module

public import HomogeneousPolicy.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Uniform finite expectations and shuffled slots

These are finite sums over equiprobable outcomes.
No assumption of independent cluster assignments is made.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace HomogeneousPolicy

universe u v

/-- Uniform finite average; probabilistic use requires a nonempty outcome type. -/
def average {Ω : Type u} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)

theorem average_sub {Ω : Type u} [Fintype Ω] (f g : Ω → ℝ) :
    average (fun ω => f ω - g ω) = average f - average g := by
  simp only [average, Finset.sum_sub_distrib, sub_div]

theorem average_const {Ω : Type u} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    average (fun _ : Ω => c) = c := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [average, nsmul_eq_mul, h]

theorem average_sum {Ω : Type u} {C : Type v} [Fintype Ω] [Fintype C]
    (f : Ω → C → ℝ) :
    average (fun ω => ∑ j : C, f ω j) = ∑ j : C, average (fun ω => f ω j) := by
  unfold average
  rw [Finset.sum_comm]
  exact Finset.sum_div _ _ _

theorem average_mul_const {Ω : Type u} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    average (fun ω => f ω * c) = average f * c := by
  unfold average
  rw [← Finset.sum_mul]
  simp only [div_eq_mul_inv]
  ring

theorem average_div_const {Ω : Type u} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    average (fun ω => f ω / c) = average f / c := by
  unfold average
  rw [← Finset.sum_div]
  simp only [div_eq_mul_inv]
  ring

theorem average_equiv {Ω : Type u} {Ξ : Type v} [Fintype Ω] [Fintype Ξ]
    (e : Ω ≃ Ξ) (f : Ξ → ℝ) : average (fun ω => f (e ω)) = average f := by
  unfold average
  rw [Equiv.sum_comp, Fintype.card_congr e]

theorem average_comm {Ω : Type u} {Ξ : Type v} [Fintype Ω] [Fintype Ξ]
    (f : Ω → Ξ → ℝ) :
    average (fun ω => average (f ω)) =
      average (fun ξ => average (fun ω => f ω ξ)) := by
  simp only [average, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm]
  congr 1
  ring

/-- Every slot has the same uniform permutation marginal, proved by a swap bijection. -/
theorem average_perm_apply {C : Type u} [Fintype C] [DecidableEq C] [Nonempty C]
    (f : C → ℝ) (j : C) :
    average (fun σ : Equiv.Perm C => f (σ j)) = average f := by
  have hsame (k : C) :
      average (fun σ : Equiv.Perm C => f (σ j)) =
        average (fun σ : Equiv.Perm C => f (σ k)) := by
    let e : Equiv.Perm C ≃ Equiv.Perm C := Equiv.mulRight (Equiv.swap j k)
    calc
      average (fun σ : Equiv.Perm C => f (σ j)) =
          average (fun σ : Equiv.Perm C => f ((e σ) j)) :=
        (average_equiv e (fun σ : Equiv.Perm C => f (σ j))).symm
      _ = average (fun σ : Equiv.Perm C => f (σ k)) := by
        congr 1
        funext σ
        simp [e, Equiv.Perm.mul_apply]
  calc
    average (fun σ : Equiv.Perm C => f (σ j)) =
        average (fun _ : C => average (fun σ : Equiv.Perm C => f (σ j))) :=
      (average_const _).symm
    _ = average (fun k : C => average (fun σ : Equiv.Perm C => f (σ k))) := by
      congr 1
      funext k
      exact hsame k
    _ = average (fun σ : Equiv.Perm C => average (fun k : C => f (σ k))) :=
      average_comm _
    _ = average (fun _ : Equiv.Perm C => average f) := by
      congr 1
      funext σ
      exact average_equiv σ f
    _ = average f := average_const _

end HomogeneousPolicy
