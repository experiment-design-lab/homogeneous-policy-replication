module

public import HomogeneousPolicy.DirichletMoments
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Simplex normalization by successive Beta integrals

The chart uses one open-unit-interval coordinate for each free simplex coordinate.
Its reference measure includes the triangular Jacobian factor at every step.
Neither this measure nor the chart depends on the Dirichlet shapes.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace HomogeneousPolicy

abbrev OpenUnit := Set.Ioo (0 : ℝ) 1

def unitIntervalVolume : Measure OpenUnit := Measure.comap Subtype.val volume

theorem unitIntervalVolume_univ : unitIntervalVolume Set.univ = 1 := by
  rw [unitIntervalVolume, comap_subtype_coe_apply measurableSet_Ioo volume Set.univ]
  simp only [Set.image_univ, Subtype.range_coe]
  change volume (Set.Ioo (0 : ℝ) 1) = 1
  norm_num

instance unitIntervalVolume_finite : IsFiniteMeasure unitIntervalVolume :=
  ⟨by rw [unitIntervalVolume_univ]; exact ENNReal.one_lt_top⟩

/-- The factor `(1-t)^n` is the tail-coordinate scaling Jacobian. -/
def jacobianInterval (n : ℕ) : Measure OpenUnit :=
  unitIntervalVolume.withDensity (fun t => ENNReal.ofReal ((1 - (t : ℝ)) ^ n))

instance jacobianInterval_finite (n : ℕ) : IsFiniteMeasure (jacobianInterval n) := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  calc
    (∫⁻ t : OpenUnit, ENNReal.ofReal ((1 - (t : ℝ)) ^ n) ∂unitIntervalVolume) ≤
        ∫⁻ _t : OpenUnit, (1 : ℝ≥0∞) ∂unitIntervalVolume := by
      apply lintegral_mono
      intro t
      apply ENNReal.ofReal_le_one.mpr
      exact pow_le_one₀ (by linarith [t.property.2]) (by linarith [t.property.1])
    _ < ∞ := by simp [unitIntervalVolume_univ]

def SimplexChart : ℕ → Type
  | 0 => Unit
  | n + 1 => OpenUnit × SimplexChart n

instance simplexChartMeasurable : (n : ℕ) → MeasurableSpace (SimplexChart n)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | n + 1 => by
      letI := simplexChartMeasurable n
      exact inferInstanceAs (MeasurableSpace (OpenUnit × SimplexChart n))

def simplexChartVolume : (n : ℕ) → Measure (SimplexChart n)
  | 0 => Measure.dirac ()
  | n + 1 => (jacobianInterval n).prod (simplexChartVolume n)

instance simplexChartVolume_finite : (n : ℕ) → IsFiniteMeasure (simplexChartVolume n)
  | 0 => inferInstanceAs (IsFiniteMeasure (Measure.dirac ()))
  | n + 1 => by
      let := simplexChartVolume_finite n
      exact inferInstanceAs (IsFiniteMeasure ((jacobianInterval n).prod (simplexChartVolume n)))

/-- All `n+1` probability coordinates, including the residual coordinate. -/
def simplexChartPoint : (n : ℕ) → SimplexChart n → Fin (n + 1) → ℝ
  | 0, _ => fun _ => 1
  | n + 1, z => Fin.cons (z.1 : ℝ) (fun i => (1 - (z.1 : ℝ)) * simplexChartPoint n z.2 i)

theorem simplexChartPoint_positive : ∀ n (z : SimplexChart n) i, 0 < simplexChartPoint n z i := by
  intro n
  induction n with
  | zero => intro z i; exact zero_lt_one
  | succ n ih =>
    intro z i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact z.1.property.1
    · exact mul_pos (sub_pos.mpr z.1.property.2) (ih z.2 i)

theorem simplexChartPoint_sum : ∀ n (z : SimplexChart n), ∑ i, simplexChartPoint n z i = 1 := by
  intro n
  induction n with
  | zero => intro z; simp [simplexChartPoint]
  | succ n ih =>
    rintro ⟨t, q⟩
    change (∑ i, Fin.cons (t : ℝ) (fun i => (1 - (t : ℝ)) * simplexChartPoint n q i) i) = 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_sum, ih]
    ring

theorem simplexChartPoint_measurable : ∀ n i, Measurable (fun z => simplexChartPoint n z i) := by
  intro n
  induction n with
  | zero => intro i; exact measurable_const
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact measurable_subtype_coe.comp measurable_fst
    · exact (measurable_const.sub (measurable_subtype_coe.comp measurable_fst)).mul
        ((ih i).comp measurable_snd)

/-- The real Beta integral is already a theorem in the pinned Mathlib. -/
theorem real_beta_integral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1)) = beta a b := by
  have hn (t : ℝ) : 0 ≤ betaPDFReal a b t := by
    unfold betaPDFReal
    split_ifs with h
    · simpa only [betaPDFReal, ite_eq_left h] using (betaPDFReal_pos h.1 h.2 ha hb).le
    · exact le_refl 0
  have hnorm : (∫ t : ℝ, betaPDFReal a b t) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn)
      (stronglyMeasurable_betaPDFReal a b).aestronglyMeasurable]
    change (∫⁻ t : ℝ, betaPDF a b t).toReal = 1
    rw [lintegral_betaPDF_eq_one ha hb, ENNReal.toReal_one]
  have hpdf : betaPDFReal a b = (Set.Ioo (0 : ℝ) 1).indicator
      (fun t => (1 / beta a b) * (t ^ (a - 1) * (1 - t) ^ (b - 1))) := by
    funext t
    simp only [betaPDFReal, Set.indicator, Set.mem_Ioo, mul_assoc]
  rw [hpdf, integral_indicator measurableSet_Ioo, integral_const_mul] at hnorm
  field_simp [ne_of_gt (beta_pos ha hb)] at hnorm
  exact hnorm

theorem jacobianInterval_beta_integral (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ t : OpenUnit, (t : ℝ) ^ (a - 1) * (1 - (t : ℝ)) ^ (b - (n + 1))
      ∂jacobianInterval n) = beta a b := by
  unfold jacobianInterval
  rw [integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have hcoeff (t : OpenUnit) : (ENNReal.ofReal ((1 - (t : ℝ)) ^ n)).toReal =
      (1 - (t : ℝ)) ^ n := ENNReal.toReal_ofReal
        (pow_nonneg (sub_nonneg.mpr t.property.2.le) n)
  simp_rw [hcoeff, smul_eq_mul]
  have hfun (t : OpenUnit) : (1 - (t : ℝ)) ^ n *
      ((t : ℝ) ^ (a - 1) * (1 - (t : ℝ)) ^ (b - (n + 1))) =
      (t : ℝ) ^ (a - 1) * (1 - (t : ℝ)) ^ (b - 1) := by
    have ht : 0 < 1 - (t : ℝ) := sub_pos.mpr t.property.2
    rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add ht]
    congr 2
    ring
  simp_rw [hfun]
  rw [unitIntervalVolume]
  exact (integral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Ioo
    (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1))).trans (real_beta_integral a b ha hb)

theorem simplexChart_kernel_split (n : ℕ) (α : Fin (n + 2) → ℝ)
    (t : OpenUnit) (q : SimplexChart n) :
    dirichletKernel α (simplexChartPoint (n + 1) (t, q)) =
      ((t : ℝ) ^ (α 0 - 1) *
        (1 - (t : ℝ)) ^ ((∑ i : Fin (n + 1), α i.succ) - (n + 1))) *
          dirichletKernel (fun i => α i.succ) (simplexChartPoint n q) := by
  have ht : 0 < 1 - (t : ℝ) := sub_pos.mpr t.property.2
  have hprod : (∏ i : Fin (n + 1),
      ((1 - (t : ℝ)) * simplexChartPoint n q i) ^ (α i.succ - 1)) =
      (1 - (t : ℝ)) ^ ((∑ i : Fin (n + 1), α i.succ) - (n + 1)) *
        ∏ i : Fin (n + 1), simplexChartPoint n q i ^ (α i.succ - 1) := by
    simp_rw [Real.mul_rpow ht.le (simplexChartPoint_positive n q _).le]
    rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos ht]
    congr 2
    simp [Finset.sum_sub_distrib]
  change (∏ i : Fin (n + 2),
    (Fin.cons (α := fun _ : Fin (n + 2) => ℝ) (t : ℝ)
      (fun i => (1 - (t : ℝ)) * simplexChartPoint n q i) i) ^ (α i - 1)) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [hprod]
  simp only [dirichletKernel, mul_assoc]

/-- Normalization for every positive shape vector, with no analytic hypothesis. -/
theorem simplexChart_hasDirichletNormalization :
    ∀ n, HasDirichletNormalization (simplexChartVolume n) (simplexChartPoint n) := by
  intro n
  induction n with
  | zero =>
    intro α hα
    have hg : Real.Gamma (α 0) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (hα 0))
    simp [simplexChartVolume, simplexChartPoint, dirichletKernel, dirichletNormalizer, hg,
      measureReal_def]
    have hd : (Measure.dirac (() : SimplexChart 0)) Set.univ = 1 :=
      Measure.dirac_apply_of_mem (Set.mem_univ (() : SimplexChart 0))
    exact (congrArg ENNReal.toReal hd).trans ENNReal.toReal_one
  | succ n ih =>
    intro α hα
    have htail : ∀ i : Fin (n + 1), 0 < α i.succ := fun i => hα i.succ
    have hsum : 0 < ∑ i : Fin (n + 1), α i.succ := positive_shape_sum _ htail
    change (∫ z : OpenUnit × SimplexChart n,
      dirichletKernel α (simplexChartPoint (n + 1) z)
        ∂(jacobianInterval n).prod (simplexChartVolume n)) = _
    simp_rw [show ∀ z : OpenUnit × SimplexChart n,
      dirichletKernel α (simplexChartPoint (n + 1) z) =
        ((z.1 : ℝ) ^ (α 0 - 1) *
          (1 - (z.1 : ℝ)) ^ ((∑ i : Fin (n + 1), α i.succ) - (n + 1))) *
            dirichletKernel (fun i => α i.succ) (simplexChartPoint n z.2) from
              fun z => simplexChart_kernel_split n α z.1 z.2]
    rw [integral_prod_mul
      (fun t : OpenUnit => (t : ℝ) ^ (α 0 - 1) *
        (1 - (t : ℝ)) ^ ((∑ i : Fin (n + 1), α i.succ) - (n + 1)))
      (fun q : SimplexChart n => dirichletKernel (fun i => α i.succ) (simplexChartPoint n q)),
      jacobianInterval_beta_integral n (α 0) (∑ i : Fin (n + 1), α i.succ) (hα 0) hsum,
      ih _ htail]
    unfold beta dirichletNormalizer
    have hprodFull : (∏ i : Fin (n + 2), Real.Gamma (α i)) =
        Real.Gamma (α 0) * ∏ i : Fin (n + 1), Real.Gamma (α i.succ) := Fin.prod_univ_succ _
    have hsumFull : (∑ i : Fin (n + 2), α i) =
        α 0 + ∑ i : Fin (n + 1), α i.succ := Fin.sum_univ_succ _
    rw [hprodFull, hsumFull]
    have hg : Real.Gamma (∑ i : Fin (n + 1), α i.succ) ≠ 0 :=
      ne_of_gt (Real.Gamma_pos_of_pos hsum)
    field_simp [hg]

/-- The reference volume is `1/n!`, rather than a probability measure. -/
theorem simplexChartVolume_real_univ (n : ℕ) :
    (simplexChartVolume n).real Set.univ = 1 / (Nat.factorial n : ℝ) := by
  have h := simplexChart_hasDirichletNormalization n (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
  have hk (s : SimplexChart n) : dirichletKernel (fun _ : Fin (n + 1) => (1 : ℝ))
      (simplexChartPoint n s) = 1 := by simp [dirichletKernel]
  simp_rw [hk] at h
  simpa [dirichletNormalizer, Real.Gamma_one, Real.Gamma_nat_eq_factorial, Nat.cast_add,
    Nat.cast_one] using h

end HomogeneousPolicy
