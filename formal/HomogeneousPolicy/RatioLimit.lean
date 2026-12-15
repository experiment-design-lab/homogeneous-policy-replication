module

public import HomogeneousPolicy.BiasAlgebra
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Cluster totals and the pooled DM limit

The sampling unit for the law of large numbers is the entire cluster.
Numerator and denominator may be dependent within a cluster.
The theorem requires integrable totals and a positive mean arm count.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Topology Function
open MeasureTheory ProbabilityTheory Filter

namespace HomogeneousPolicy

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω}

/-- The pooled arm mean formed from the first `n` cluster totals. -/
def pooledArmRatio (X : ℕ → Ω → S) (u c : S → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ j ∈ Finset.range n, u (X j ω)) / (∑ j ∈ Finset.range n, c (X j ω))

theorem pooledArmRatio_strong_law
    (X : ℕ → Ω → S) (u c : S → ℝ)
    (hu : Measurable u) (hc : Measurable c)
    (hU : Integrable (fun ω => u (X 0 ω)) μ)
    (hC : Integrable (fun ω => c (X 0 ω)) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hpos : 0 < ∫ ω, c (X 0 ω) ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => pooledArmRatio X u c n ω) atTop
      (𝓝 ((∫ ω, u (X 0 ω) ∂μ) / (∫ ω, c (X 0 ω) ∂μ))) := by
  have hsu := strong_law_ae_real (fun j ω => u (X j ω)) hU
    (fun i j hij => (hindep hij).comp hu hu) (fun j => (hident j).comp hu)
  have hsc := strong_law_ae_real (fun j ω => c (X j ω)) hC
    (fun i j hij => (hindep hij).comp hc hc) (fun j => (hident j).comp hc)
  filter_upwards [hsu, hsc] with ω hωu hωc
  have hratio := hωu.div hωc (ne_of_gt hpos)
  apply hratio.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  change ((∑ j ∈ Finset.range n, u (X j ω)) / (n : ℝ)) /
    ((∑ j ∈ Finset.range n, c (X j ω)) / (n : ℝ)) = _
  exact div_div_div_cancel_right₀ hnR _ _

/-- Positive population arm counts imply eventually positive observed denominators a.s. -/
theorem pooledArmRatio_eventually_positive_count
    (X : ℕ → Ω → S) (c : S → ℝ) (hc : Measurable c)
    (hC : Integrable (fun ω => c (X 0 ω)) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hpos : 0 < ∫ ω, c (X 0 ω) ∂μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, 0 < ∑ j ∈ Finset.range n, c (X j ω) := by
  have hsc := strong_law_ae_real (fun j ω => c (X j ω)) hC
    (fun i j hij => (hindep hij).comp hc hc) (fun j => (hident j).comp hc)
  filter_upwards [hsc] with ω hω
  filter_upwards [hω.eventually (lt_mem_nhds hpos), eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  exact (div_pos_iff.mp hn).resolve_right (fun h => (not_lt_of_gt hnR) h.2) |>.1

/-- Pooled DM uses a separate ratio of cluster totals for each arm. -/
def pooledDM {Arm : Type*} (X : ℕ → Ω → S) (u c : Arm → S → ℝ)
    (m control : Arm) (n : ℕ) (ω : Ω) : ℝ :=
  pooledArmRatio X (u m) (c m) n ω - pooledArmRatio X (u control) (c control) n ω

theorem pooledDM_strong_law {Arm : Type*}
    (X : ℕ → Ω → S) (u c : Arm → S → ℝ) (m control : Arm)
    (hu : ∀ a, Measurable (u a)) (hc : ∀ a, Measurable (c a))
    (hU : ∀ a, Integrable (fun ω => u a (X 0 ω)) μ)
    (hC : ∀ a, Integrable (fun ω => c a (X 0 ω)) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hpos : ∀ a, 0 < ∫ ω, c a (X 0 ω) ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => pooledDM X u c m control n ω) atTop
      (𝓝 ((∫ ω, u m (X 0 ω) ∂μ) / (∫ ω, c m (X 0 ω) ∂μ) -
        (∫ ω, u control (X 0 ω) ∂μ) / (∫ ω, c control (X 0 ω) ∂μ))) := by
  filter_upwards [pooledArmRatio_strong_law X (u m) (c m) (hu m) (hc m)
    (hU m) (hC m) hindep hident (hpos m),
    pooledArmRatio_strong_law X (u control) (c control) (hu control) (hc control)
      (hU control) (hC control) hindep hident (hpos control)] with ω hm hc₀
  exact hm.sub hc₀

/-- Almost-sure convergence supplies the manuscript's convergence in probability. -/
theorem pooledDM_probability_limit {Arm : Type*} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → S) (u c : Arm → S → ℝ) (m control : Arm)
    (hu : ∀ a, Measurable (u a)) (hc : ∀ a, Measurable (c a))
    (hU : ∀ a, Integrable (fun ω => u a (X 0 ω)) μ)
    (hC : ∀ a, Integrable (fun ω => c a (X 0 ω)) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hpos : ∀ a, 0 < ∫ ω, c a (X 0 ω) ∂μ) :
    TendstoInMeasure μ (pooledDM X u c m control) atTop
      (fun _ => (∫ ω, u m (X 0 ω) ∂μ) / (∫ ω, c m (X 0 ω) ∂μ) -
        (∫ ω, u control (X 0 ω) ∂μ) / (∫ ω, c control (X 0 ω) ∂μ)) := by
  have hmeans (a : Arm) (n : ℕ) :
      AEStronglyMeasurable (pooledArmRatio X (u a) (c a) n) μ := by
    have hnu : Integrable (fun ω => ∑ j ∈ Finset.range n, u a (X j ω)) μ :=
      integrable_finsetSum _ (fun j _ =>
        (((hident j).comp (hu a)).integrable_iff).mpr (hU a))
    have hnc : Integrable (fun ω => ∑ j ∈ Finset.range n, c a (X j ω)) μ :=
      integrable_finsetSum _ (fun j _ =>
        (((hident j).comp (hc a)).integrable_iff).mpr (hC a))
    exact (hnu.aemeasurable.div hnc.aemeasurable).aestronglyMeasurable
  exact tendstoInMeasure_of_tendsto_ae
    (fun n => (hmeans m n).sub (hmeans control n))
    (pooledDM_strong_law X u c m control hu hc hU hC hindep hident hpos)

/-- The empty-arm probability tends to zero under the same positive-mean count law. -/
theorem empty_arm_probability_tendsto_zero [IsProbabilityMeasure μ]
    (X : ℕ → Ω → S) (c : S → ℝ) (hc : Measurable c)
    (hX : ∀ j, Measurable (X j))
    (hC : Integrable (fun ω => c (X 0 ω)) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hpos : 0 < ∫ ω, c (X 0 ω) ∂μ) :
    Tendsto (fun n => μ.real {ω | (∑ j ∈ Finset.range n, c (X j ω)) = 0}) atTop (𝓝 0) := by
  let E (n : ℕ) : Set Ω := {ω | (∑ j ∈ Finset.range n, c (X j ω)) = 0}
  let F (n : ℕ) : Ω → ℝ := (E n).indicator (fun _ => 1)
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_eq_fun (Finset.measurable_sum (Finset.range n)
      (fun j _ => hc.comp (hX j))) measurable_const
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (measurable_const.indicator (hE n)).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ (1 : ℝ) := by
    filter_upwards [] with ω
    by_cases h : ω ∈ E n <;> simp [F, h]
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [pooledArmRatio_eventually_positive_count X c hc hC hindep hident hpos]
      with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    simp [F, E, ne_of_gt hn]
  have hi := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ)) hFm
    (integrable_const 1) hbound hlim
  have hint (n : ℕ) : (∫ ω, F n ω ∂μ) = μ.real (E n) := by
    simpa only [F, smul_eq_mul, mul_one] using
      (integral_indicator_const (μ := μ) (1 : ℝ) (hE n))
  simp_rw [hint] at hi
  simpa only [E, integral_zero] using hi

/-- Conditioning on events whose probability tends to one preserves consistency. -/
theorem conditioned_failure_probability_tendsto_zero [IsProbabilityMeasure μ]
    (B G : ℕ → Set Ω)
    (hB : Tendsto (fun n => μ.real (B n)) atTop (𝓝 0))
    (hG : Tendsto (fun n => μ.real (G n)) atTop (𝓝 1)) :
    Tendsto (fun n => μ.real (B n ∩ G n) / μ.real (G n)) atTop (𝓝 0) := by
  have hratio := hB.div hG (by norm_num : (1 : ℝ) ≠ 0)
  simp only [zero_div] at hratio
  exact squeeze_zero
    (fun n => div_nonneg measureReal_nonneg measureReal_nonneg)
    (fun n => div_le_div_of_nonneg_right (measureReal_mono Set.inter_subset_left)
      measureReal_nonneg) hratio

end HomogeneousPolicy
