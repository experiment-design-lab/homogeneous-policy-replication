module

public import HomogeneousPolicy.SimplexNormalization
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Identification with coordinate Lebesgue measure

The free simplex coordinates are positive and sum to less than one.
The chart reference measure is transported to Lebesgue measure restricted to this set.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace HomogeneousPolicy

def openCoordinateSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ (∑ i, x i) < 1}

theorem openCoordinateSimplex_measurable (n : ℕ) : MeasurableSet (openCoordinateSimplex n) := by
  have hpos : MeasurableSet {x : Fin n → ℝ | ∀ i, 0 < x i} := by
    have hset : {x : Fin n → ℝ | ∀ i, 0 < x i} =
        ⋂ i : Fin n, {x : Fin n → ℝ | 0 < x i} := by ext x; simp
    rw [hset]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
  have hsum : Measurable (fun x : Fin n → ℝ => ∑ i, x i) :=
    Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)
  exact hpos.inter (measurableSet_lt hsum measurable_const)

def simplexFreeCoordinates : (n : ℕ) → SimplexChart n → Fin n → ℝ
  | 0, _ => Fin.elim0
  | n + 1, z => Fin.cons (z.1 : ℝ)
      (fun i => (1 - (z.1 : ℝ)) * simplexFreeCoordinates n z.2 i)

theorem simplexFreeCoordinates_measurable : ∀ n, Measurable (simplexFreeCoordinates n) := by
  intro n
  induction n with
  | zero => exact measurable_pi_iff.mpr (fun i => Fin.elim0 i)
  | succ n ih =>
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact measurable_subtype_coe.comp measurable_fst
    · exact (measurable_const.sub (measurable_subtype_coe.comp measurable_fst)).mul
        (((measurable_pi_apply i).comp ih).comp measurable_snd)

theorem simplexFreeCoordinates_mem : ∀ n (z : SimplexChart n),
    simplexFreeCoordinates n z ∈ openCoordinateSimplex n := by
  intro n
  induction n with
  | zero => intro z; simp [openCoordinateSimplex]
  | succ n ih =>
    rintro ⟨t, q⟩
    have ht : 0 < 1 - (t : ℝ) := sub_pos.mpr t.property.2
    rcases ih q with ⟨hpos, hsum⟩
    constructor
    · intro i
      refine Fin.cases t.property.1 (fun i => mul_pos ht (hpos i)) i
    · change (∑ i, Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (t : ℝ)
        (fun i => (1 - (t : ℝ)) * simplexFreeCoordinates n q i) i) < 1
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← Finset.mul_sum]
      nlinarith

/-- Multiplication of `n` free coordinates has Jacobian `r^n`. -/
theorem coordinate_lintegral_scaling (n : ℕ) (r : ℝ) (hr : 0 < r)
    (D : Set (Fin n → ℝ)) (hD : MeasurableSet D)
    (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ENNReal.ofReal (r ^ n) * (∫⁻ x in D, f (r • x)) =
      ∫⁻ y in {y : Fin n → ℝ | r⁻¹ • y ∈ D}, f y := by
  let T : Set (Fin n → ℝ) := {y | r⁻¹ • y ∈ D}
  have hT : MeasurableSet T := hD.preimage (measurable_const_smul r⁻¹)
  have hmap : Measure.map (fun x : Fin n → ℝ => r • x) volume =
      ENNReal.ofReal ((r ^ n)⁻¹) • volume := by
    simpa [Module.finrank_pi, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le n))] using
      (Measure.map_addHaar_smul (volume : Measure (Fin n → ℝ)) (ne_of_gt hr))
  have hchange : (∫⁻ x : Fin n → ℝ, T.indicator f (r • x)) =
      ENNReal.ofReal ((r ^ n)⁻¹) * ∫⁻ y : Fin n → ℝ, T.indicator f y := by
    rw [← lintegral_map (hf.indicator hT) (measurable_const_smul r), hmap, lintegral_smul_measure]
    rfl
  have heq (x : Fin n → ℝ) : T.indicator f (r • x) = D.indicator
      (fun x => f (r • x)) x := by
    have hcancel : r⁻¹ • r • x = x := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
    by_cases hx : x ∈ D <;> simp [T, Set.indicator, hcancel, hx]
  simp_rw [heq] at hchange
  rw [lintegral_indicator hD, lintegral_indicator hT] at hchange
  rw [hchange, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le n),
    mul_inv_cancel₀ (pow_ne_zero n (ne_of_gt hr)), ENNReal.ofReal_one, one_mul]

/-- A positive first coordinate leaves a scaled copy of the lower-dimensional simplex. -/
theorem coordinateSimplex_slice (n : ℕ) (t : OpenUnit) (y : Fin n → ℝ) :
    Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (t : ℝ) y ∈ openCoordinateSimplex (n + 1) ↔
      (1 - (t : ℝ))⁻¹ • y ∈ openCoordinateSimplex n := by
  have ht : 0 < 1 - (t : ℝ) := sub_pos.mpr t.property.2
  unfold openCoordinateSimplex
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← Finset.mul_sum]
  constructor
  · rintro ⟨⟨_, hy⟩, hs⟩
    refine ⟨fun i => mul_pos (inv_pos.mpr ht) (hy i), ?_⟩
    exact (inv_mul_lt_iff₀ ht).mpr (by linarith)
  · rintro ⟨hy, hs⟩
    refine ⟨⟨t.property.1, fun i => (mul_pos_iff_of_pos_left (inv_pos.mpr ht)).mp (hy i)⟩, ?_⟩
    have hsum := (inv_mul_lt_iff₀ ht).mp hs
    linarith

theorem coordinateCons_measurable (n : ℕ) : Measurable
    (fun z : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ : Fin (n + 1) => ℝ) z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro i
  exact Fin.cases measurable_fst (fun i => (measurable_pi_apply i).comp measurable_snd) i

theorem coordinateSimplex_first_mem (n : ℕ) (t : ℝ) (y : Fin n → ℝ)
    (h : Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t y ∈ openCoordinateSimplex (n + 1)) :
    t ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases h with ⟨hpos, hsum⟩
  have ht : 0 < t := hpos 0
  have hy : ∀ i, 0 < y i := fun i => hpos i.succ
  have hnonneg : 0 ≤ ∑ i : Fin n, y i := Finset.sum_nonneg (fun i _ => (hy i).le)
  rw [Fin.sum_univ_succ] at hsum
  simp only [Fin.cons_zero, Fin.cons_succ] at hsum
  exact ⟨ht, by linarith⟩

theorem lintegral_coordinateCons (n : ℕ) (f : (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ t : ℝ, ∫⁻ y : Fin n → ℝ,
      f (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hi := MeasurePreserving.lintegral_map_equiv f e.symm (MeasurePreserving.symm e hp)
  have heq (z : ℝ × (Fin n → ℝ)) : e.symm z =
      Fin.cons (α := fun _ : Fin (n + 1) => ℝ) z.1 z.2 := by
    simp [e, MeasurableEquiv.piFinSuccAbove]
  simp_rw [heq] at hi
  have hwhole : Measurable (fun z : ℝ × (Fin n → ℝ) =>
      f (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) z.1 z.2)) :=
    hf.comp (coordinateCons_measurable n)
  rw [hi]
  change (∫⁻ z : ℝ × (Fin n → ℝ), f (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) z.1 z.2)
    ∂(volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) = _
  exact lintegral_prod _ hwhole.aemeasurable

theorem jacobianInterval_lintegral (n : ℕ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t : OpenUnit, f (t : ℝ) ∂jacobianInterval n) =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ n) * f t := by
  unfold jacobianInterval
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable unitIntervalVolume
    (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  exact lintegral_subtype_comap measurableSet_Ioo
    (fun t : ℝ => ENNReal.ofReal ((1 - t) ^ n) * f t)

/-- The chart reference measure is exactly coordinate Lebesgue measure on the simplex. -/
theorem simplexChart_coordinate_measure : ∀ n,
    Measure.map (simplexFreeCoordinates n) (simplexChartVolume n) =
      (volume : Measure (Fin n → ℝ)).restrict (openCoordinateSimplex n) := by
  intro n
  induction n with
  | zero =>
    have hD : openCoordinateSimplex 0 = Set.univ := by ext x; simp [openCoordinateSimplex]
    rw [hD, Measure.restrict_univ, Measure.volume_pi_eq_dirac]
    change Measure.map (simplexFreeCoordinates 0) (Measure.dirac (() : SimplexChart 0)) = _
    exact (Measure.map_dirac' (simplexFreeCoordinates_measurable 0) (() : SimplexChart 0)).trans
      (congrArg Measure.dirac (Subsingleton.elim _ _))
  | succ n ih =>
    apply Measure.ext_of_lintegral
    intro f hf
    have hD := openCoordinateSimplex_measurable n
    have hDfull := openCoordinateSimplex_measurable (n + 1)
    have hcons (t : ℝ) : Measurable
        (fun y : Fin n → ℝ => Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t y) :=
      (coordinateCons_measurable n).comp (measurable_const.prodMk measurable_id)
    have hinner (t : ℝ) :
        (∫⁻ q : SimplexChart n, f (Fin.cons (α := fun _ : Fin (n + 1) => ℝ)
          t ((1 - t) • simplexFreeCoordinates n q)) ∂simplexChartVolume n) =
        ∫⁻ y in openCoordinateSimplex n,
          f (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t ((1 - t) • y)) := by
      rw [← ih]
      have hg : Measurable (fun y : Fin n → ℝ =>
          f (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t ((1 - t) • y))) :=
        (hf.comp (hcons t)).comp (measurable_const_smul (1 - t))
      exact (lintegral_map hg (simplexFreeCoordinates_measurable n)).symm
    rw [lintegral_map hf (simplexFreeCoordinates_measurable (n + 1))]
    change (∫⁻ z : OpenUnit × SimplexChart n,
      f (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (z.1 : ℝ)
        ((1 - (z.1 : ℝ)) • simplexFreeCoordinates n z.2))
      ∂(jacobianInterval n).prod (simplexChartVolume n)) = _
    have hwhole : Measurable (fun z : OpenUnit × SimplexChart n =>
      f (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (z.1 : ℝ)
        ((1 - (z.1 : ℝ)) • simplexFreeCoordinates n z.2))) :=
      hf.comp (simplexFreeCoordinates_measurable (n + 1))
    rw [lintegral_prod _ hwhole.aemeasurable]
    rw [jacobianInterval_lintegral n (fun t => ∫⁻ q : SimplexChart n,
      f (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t
        ((1 - t) • simplexFreeCoordinates n q)) ∂simplexChartVolume n)]
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator hDfull,
      lintegral_coordinateCons (n := n) _ (hf.indicator hDfull)]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · have hcf : Measurable (fun y : Fin n → ℝ =>
          f (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t y)) := hf.comp (hcons t)
      rw [Set.indicator_of_mem ht, hinner t,
        coordinate_lintegral_scaling n (1 - t) (sub_pos.mpr ht.2)
          (openCoordinateSimplex n) hD _ hcf]
      have hscaled : MeasurableSet {y : Fin n → ℝ | (1 - t)⁻¹ • y ∈ openCoordinateSimplex n} :=
        hD.preimage (measurable_const_smul (1 - t)⁻¹)
      rw [← lintegral_indicator hscaled]
      apply lintegral_congr
      intro y
      have heq := coordinateSimplex_slice n ⟨t, ht⟩ y
      by_cases hy : Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t y ∈ openCoordinateSimplex (n + 1)
      · simp [Set.indicator, hy, heq.mp hy]
      · have hn := not_congr heq |>.mp hy
        simp [Set.indicator, hy, hn]
    · rw [Set.indicator_of_notMem ht]
      have hn (y : Fin n → ℝ) :
          Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t y ∉ openCoordinateSimplex (n + 1) :=
        fun h => ht (coordinateSimplex_first_mem n t y h)
      simp only [Set.indicator_of_notMem (hn _), lintegral_zero]

/-- Add the final probability coordinate determined by the unit-sum constraint. -/
def coordinateSimplexPoint (n : ℕ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc x (1 - ∑ i, x i)

theorem simplexFreeCoordinates_eq_point : ∀ n (z : SimplexChart n) i,
    simplexFreeCoordinates n z i = simplexChartPoint n z i.castSucc := by
  intro n
  induction n with
  | zero => intro z i; exact Fin.elim0 i
  | succ n ih =>
    rintro ⟨t, q⟩ i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · change (1 - (t : ℝ)) * simplexFreeCoordinates n q i =
        (1 - (t : ℝ)) * simplexChartPoint n q i.castSucc
      rw [ih]

theorem simplexChartPoint_last (n : ℕ) (z : SimplexChart n) :
    simplexChartPoint n z (Fin.last n) = 1 - ∑ i : Fin n, simplexFreeCoordinates n z i := by
  have hsum := simplexChartPoint_sum n z
  rw [Fin.sum_univ_castSucc] at hsum
  simp_rw [← simplexFreeCoordinates_eq_point] at hsum
  linarith

theorem coordinateSimplexPoint_chart (n : ℕ) (z : SimplexChart n) :
    coordinateSimplexPoint n (simplexFreeCoordinates n z) = simplexChartPoint n z := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · exact (Fin.snoc_last _ _).trans (simplexChartPoint_last n z).symm
  · exact (Fin.snoc_castSucc _ _ i).trans (simplexFreeCoordinates_eq_point n z i)

theorem coordinateSimplexPoint_measurable (n : ℕ) : Measurable (coordinateSimplexPoint n) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have hsum : Measurable (fun x : Fin n → ℝ => ∑ i, x i) :=
      Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)
    have hresidual : Measurable (fun x : Fin n → ℝ => 1 - ∑ i, x i) := measurable_const.sub hsum
    simpa only [coordinateSimplexPoint, Fin.snoc_last] using hresidual
  · simpa only [coordinateSimplexPoint, Fin.snoc_castSucc] using
      (measurable_pi_apply i : Measurable (fun x : Fin n → ℝ => x i))

/-- The paper's normalizing integral, with ordinary coordinate Lebesgue measure. -/
theorem coordinateSimplex_dirichlet_integral (n : ℕ) (α : Fin (n + 1) → ℝ)
    (hα : ∀ a, 0 < α a) :
    (∫ x in openCoordinateSimplex n, dirichletKernel α (coordinateSimplexPoint n x)) =
      dirichletNormalizer α := by
  have hkernel : Measurable (fun x : Fin n → ℝ => dirichletKernel α (coordinateSimplexPoint n x)) :=
    Finset.measurable_prod Finset.univ (fun a _ =>
      ((measurable_pi_apply a).comp (coordinateSimplexPoint_measurable n)).pow_const (α a - 1))
  rw [← simplexChart_coordinate_measure n]
  rw [integral_map (simplexFreeCoordinates_measurable n).aemeasurable hkernel.aestronglyMeasurable]
  simp_rw [coordinateSimplexPoint_chart]
  exact simplexChart_hasDirichletNormalization n α hα

end HomogeneousPolicy
