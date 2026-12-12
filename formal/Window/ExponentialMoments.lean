import Window.Extremes
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# No ties and p-th moments of the limiting points

The hypotheses are exactly those from `Window.Extremes`. We first identify
the pushforward of each row with mathlib's exponential probability measure.
The paper index of Lean's row `j` is `j+1`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators ENNReal
noncomputable section
namespace Window.Extremes
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ} {p : ℝ}

variable (h : ScaledExponentials μ X)
include h

/-- Recover the Borel law of each point from its survival probabilities at x > 0. -/
theorem row_law (j : ℕ) : μ.map (X j) = expMeasure ((j : ℝ) + 1) := by
  let r := (j : ℝ) + 1
  have hr : 0 < r := by unfold r; positivity
  let ν := μ.map (X j)
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map (h.meas j).aemeasurable
  haveI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasureExponential hr
  have heq : ∀ x : ℝ, 0 < x → cdf ν x = cdf (expMeasure r) x := by
    intro x hx
    change cdf ν x = exponentialCDFReal r x
    rw [cdf_eq_real, exponentialCDFReal_eq hr, if_pos hx.le]
    have he : ν.real (Ioi x) = q x j := by
      unfold ν
      rw [map_measureReal_apply (h.meas j) measurableSet_Ioi]
      exact h.tail x hx j
    rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, measureReal_univ_eq_one, he,
      q, neg_mul]
  have hz : cdf ν 0 = cdf (expMeasure r) 0 := by
    have h₁ : ContinuousWithinAt (cdf ν) (Ioi 0) 0 := ((cdf ν).right_continuous 0).mono Ioi_subset_Ici_self
    have h₂ : ContinuousWithinAt (cdf (expMeasure r)) (Ioi 0) 0 := ((cdf (expMeasure r)).right_continuous 0).mono Ioi_subset_Ici_self
    have he : (cdf ν : ℝ → ℝ) =ᶠ[𝓝[>] (0 : ℝ)] cdf (expMeasure r) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact heq x hx
    exact tendsto_nhds_unique (h₁.tendsto.congr' he) h₂.tendsto
  have hzero : cdf (expMeasure r) 0 = 0 := by
    change exponentialCDFReal r 0 = 0
    simp [exponentialCDFReal_eq hr]
  apply Measure.eq_of_cdf ν (expMeasure r)
  ext x
  by_cases hx : 0 < x
  · exact heq x hx
  have hy := le_of_not_gt hx
  exact (le_antisymm (((cdf ν).mono hy).trans_eq (hz.trans hzero)) (cdf_nonneg ν x)).trans
    (le_antisymm (((cdf (expMeasure r)).mono hy).trans_eq hzero)
      (cdf_nonneg (expMeasure r) x)).symm

theorem positive_ae : ∀ᵐ ω ∂μ, ∀ j, 0 < X j ω := by
  apply ae_all_iff.mpr
  intro j
  rw [ae_iff]
  have hr : 0 < (j : ℝ) + 1 := by positivity
  haveI : IsProbabilityMeasure (expMeasure ((j : ℝ) + 1)) :=
    isProbabilityMeasureExponential hr
  have he : {ω | ¬ 0 < X j ω} = X j ⁻¹' Iic 0 := by ext; simp
  rw [he, ← Measure.map_apply (h.meas j) measurableSet_Iic, row_law h,
    ← ofReal_cdf]
  change ENNReal.ofReal (exponentialCDFReal ((j : ℝ) + 1) 0) = 0
  simp [exponentialCDFReal_eq hr]

/-- Countably many pairs may all be excluded simultaneously. -/
theorem no_ties : ∀ᵐ ω ∂μ, Function.Injective (fun j => X j ω) := by
  have hpair : ∀ i j : ℕ, i ≠ j → ∀ᵐ ω ∂μ, X i ω ≠ X j ω := by
    intro i j hij
    let D := {u : ℝ × ℝ | u.1 = u.2}
    have hm : MeasurableSet D := (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hi := (indepFun_iff_map_prod_eq_prod_map_map (h.meas i).aemeasurable
      (h.meas j).aemeasurable).mp (h.indep.indepFun hij)
    have hd : ∀ y : ℝ, μ.map (X j) (Prod.mk y ⁻¹' D) = 0 := by
      intro y
      have he : Prod.mk y ⁻¹' D = {y} := by ext; simp [D, eq_comm]
      rw [he, row_law h]
      exact withDensity_absolutelyContinuous volume (gammaPDF 1 ((j : ℝ) + 1))
        (measure_singleton y)
    rw [ae_iff]
    have he : {ω | ¬ X i ω ≠ X j ω} = (fun ω => (X i ω, X j ω)) ⁻¹' D := by
      ext; simp [D]
    rw [he, ← Measure.map_apply ((h.meas i).prodMk (h.meas j)) hm, hi, Measure.prod_apply hm]
    simp [hd]
  have hall : ∀ᵐ ω ∂μ, ∀ i j, i ≠ j → X i ω ≠ X j ω := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · filter_upwards [hpair i j hij] with ω hω
      exact fun _ => hω
  filter_upwards [hall] with ω hω
  exact fun i j he => Classical.byContradiction fun hij => hω i j hij he

/-- Integration against the concrete one-row density. -/
theorem row_integral (j : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ ω, f (X j ω) ∂μ) =
    ((j : ℝ) + 1) * ∫ y in Ioi (0 : ℝ), f y * Real.exp (-((j : ℝ) + 1) * y) := by
  rw [← integral_map (h.meas j).aemeasurable hf.aestronglyMeasurable, row_law h]
  let r := (j : ℝ) + 1
  have hr : 0 < r := by unfold r; positivity
  change (∫ y, f y ∂volume.withDensity (exponentialPDF r)) =
    r * ∫ y in Ioi (0 : ℝ), f y * Real.exp (-r * y)
  rw [integral_withDensity_eq_integral_toReal_smul (f := exponentialPDF r)
    (measurable_exponentialPDFReal r).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    ← integral_const_mul, ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : 0 ≤ y
  · simp only [exponentialPDF_of_nonneg hy,
      ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_pos _).le),
      smul_eq_mul, Set.indicator_of_mem (show y ∈ Ici (0 : ℝ) from hy), neg_mul]
    ring
  · simp [exponentialPDF_of_neg (lt_of_not_ge hy), Set.indicator, hy]

/-- Real moments of each row, obtained by evaluating the Gamma integral. -/
theorem row_moment (hp : 0 < p) (j : ℕ) :
    (∫ ω, ‖X j ω‖ ^ p ∂μ) = Real.Gamma (p + 1) * (1 / ((j : ℝ) + 1) ^ p) := by
  let r := (j : ℝ) + 1
  have hr : 0 < r := by unfold r; positivity
  rw [row_integral h j (fun y => ‖y‖ ^ p) (measurable_id.norm.pow_const p)]
  have he : (∫ y in Ioi (0 : ℝ), ‖y‖ ^ p * Real.exp (-r * y)) =
      ∫ y in Ioi (0 : ℝ), y ^ p * Real.exp (-r * y ^ (1 : ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [Real.norm_of_nonneg (le_of_lt hy), Real.rpow_one]
  change r * (∫ y in Ioi (0 : ℝ), ‖y‖ ^ p * Real.exp (-r * y)) = _
  rw [he, integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (by linarith : -1 < p) hr,
    div_one, div_one, div_one, Real.rpow_neg hr.le, Real.rpow_add hr, Real.rpow_one]
  change _ = Real.Gamma (p + 1) * (1 / r ^ p)
  have hp' := Real.rpow_pos_of_pos hr p
  field_simp
  ring

private theorem row_integrable (hp : 0 < p) (j : ℕ) :
    Integrable (fun ω => ‖X j ω‖ ^ p) μ := by
  apply Integrable.of_integral_ne_zero
  rw [row_moment h hp]
  have hg := Real.Gamma_pos_of_pos (show 0 < p + 1 by linarith)
  positivity

omit h in
theorem summable_tail (hp : 1 < p) (d : ℕ) :
    Summable (fun j : ℕ => 1 / (((j + d : ℕ) : ℝ) + 1) ^ p) := by
  have hm := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff d).mpr hm

private theorem summable_moments (hp : 1 < p) (d : ℕ) :
    Summable (fun j : ℕ => ∫ ω, ‖X (j+d) ω‖ ^ p ∂μ) := by
  simp_rw [row_moment h (zero_lt_one.trans hp)]
  exact (summable_tail hp d).mul_left _

/-- Expected p-th power of the norm of the rows after paper index d.
The choice d = 0 is the full moment identity in Section 4. -/
theorem expected_p_tail (hp : 1 < p) (d : ℕ) :
    (∫ ω, ∑' j : ℕ, ‖X (j+d) ω‖ ^ p ∂μ) =
      Real.Gamma (p + 1) * ∑' j : ℕ, 1 / (((j + d : ℕ) : ℝ) + 1) ^ p := by
  have hp' := zero_lt_one.trans hp
  have hsm : Summable (fun j : ℕ => ∫ ω, ‖‖X (j+d) ω‖ ^ p‖ ∂μ) := by
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact summable_moments h hp d
  rw [← integral_tsum_of_summable_integral_norm
    (fun j : ℕ => row_integrable h hp' (j+d)) hsm]
  simp_rw [row_moment h hp', tsum_mul_left]

theorem expected_p_sum (hp : 1 < p) :
    (∫ ω, ∑' j : ℕ, ‖X j ω‖ ^ p ∂μ) =
      Real.Gamma (p + 1) * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ p := by
  simpa only [Nat.add_zero] using expected_p_tail h hp 0

/-- For each real p > 1, the full sequence of points belongs to ℓ^p almost surely. -/
theorem lp_ae (hp : 1 < p) :
    ∀ᵐ ω ∂μ, Summable (fun j : ℕ => ‖X j ω‖ ^ p) := by
  let F (j : ℕ) (ω : Ω) := ENNReal.ofReal (‖X j ω‖ ^ p)
  have hm : ∀ j, Measurable (F j) :=
    fun j => ((h.meas j).norm.pow_const p).ennreal_ofReal
  have hfin : (∫⁻ ω, ∑' j, F j ω ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
    have he : ∀ j, (∫⁻ ω, F j ω ∂μ) = ENNReal.ofReal (∫ ω, ‖X j ω‖ ^ p ∂μ) := by
      intro j
      exact (ofReal_integral_eq_lintegral_ofReal (row_integrable h (zero_lt_one.trans hp) j)
        (Eventually.of_forall fun ω => Real.rpow_nonneg (norm_nonneg _) _)).symm
    simp_rw [he]
    have hsum : Summable (fun j => ∫ ω, ‖X j ω‖ ^ p ∂μ) := by
      simpa only [Nat.add_zero] using summable_moments h hp 0
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hm) hfin] with ω hω
  simpa only [F, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
    using ENNReal.summable_toReal hω.ne

/-- The expected p-th power of the discarded tail can be made arbitrarily small. -/
theorem expected_p_tail_vanishes (hp : 1 < p) :
    Tendsto (fun d : ℕ => ∫ ω, ∑' j : ℕ, ‖X (j+d) ω‖ ^ p ∂μ) atTop (𝓝 0) := by
  simp_rw [expected_p_tail h hp]
  simpa only [mul_zero] using
    (tendsto_sum_nat_add (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ p)).const_mul (Real.Gamma (p + 1))

/-- The one-row Laplace transform at parameter 1. -/
theorem laplace_row (j : ℕ) :
    (∫ ω, Real.exp (-(X j ω)) ∂μ) = ((j : ℝ) + 1) / ((j : ℝ) + 1 + 1) := by
  rw [row_integral h j (fun y => Real.exp (-y)) measurable_id.neg.exp]
  have he : (fun y : ℝ => Real.exp (-y) * Real.exp (-((j : ℝ) + 1) * y)) =
      fun y => Real.exp (-((j : ℝ) + 1 + 1) * y) := by
    funext y
    rw [← Real.exp_add]
    congr 1
    ring
  have hn : -((j : ℝ) + 1 + 1) < 0 := by
    have := Nat.cast_nonneg (α := ℝ) j
    linarith
  rw [he, integral_exp_mul_Ioi hn, mul_zero, Real.exp_zero, neg_div_neg_eq]
  ring

/-- Independence makes the Laplace transform of each partial sum telescope. -/
theorem laplace_partial (n : ℕ) :
    (∫ ω, Real.exp (-(∑ j ∈ Finset.range n, X j ω)) ∂μ) = 1 / ((n : ℝ) + 1) := by
  let f := fun (j : ℕ) (ω : Ω) => Real.exp (-(X j ω))
  have hfi : iIndepFun f μ := h.indep.comp
    (fun _ y => Real.exp (-y)) (fun _ => measurable_id.neg.exp)
  have hfm : ∀ j, Measurable (f j) := fun j => (h.meas j).neg.exp
  have hprod : ∀ n : ℕ, (∏ j ∈ Finset.range n, f j) =
      fun ω => Real.exp (-(∑ j ∈ Finset.range n, X j ω)) := by
    intro m
    ext ω
    rw [Finset.prod_apply, ← Finset.sum_neg_distrib, Real.exp_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : Measurable (∏ j ∈ Finset.range n, f j) := by
      rw [hprod]
      exact (Finset.measurable_sum _ (fun j _ => h.meas j)).neg.exp
    have hi := (hfi.indepFun_prod_range_succ hfm n).integral_mul
      hm.aestronglyMeasurable (hfm n).aestronglyMeasurable
    rw [← hprod (n+1), Finset.prod_range_succ, hi, hprod, ih]
    have hf : integral μ (f n) = ((n : ℝ) + 1) / ((n : ℝ) + 1 + 1) := laplace_row h n
    rw [hf, Nat.cast_succ]
    field_simp

/-- No bounded partial-sum event can have positive probability. -/
private theorem not_bounded (m : ℕ) :
    ∀ᵐ ω ∂μ, ¬(∀ n : ℕ, (∑ j ∈ Finset.range n, X j ω) ≤ (m : ℝ)) := by
  let A := {ω | ∀ n : ℕ, (∑ j ∈ Finset.range n, X j ω) ≤ (m : ℝ)}
  have hm : MeasurableSet A := by
    simp only [A, setOf_forall]
    exact MeasurableSet.iInter fun n =>
      measurableSet_le (Finset.measurable_sum _ (fun j _ => h.meas j)) measurable_const
  have hle : ∀ n : ℕ, μ.real A * Real.exp (-(m : ℝ)) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hint : Integrable (fun ω => Real.exp (-(∑ j ∈ Finset.range n, X j ω))) μ := by
      apply Integrable.of_integral_ne_zero
      rw [laplace_partial h]
      positivity
    rw [← laplace_partial h n, ← smul_eq_mul, ← integral_indicator_const _ hm]
    apply integral_mono_ae ((integrable_const _).indicator hm) hint
    filter_upwards with ω
    by_cases hw : ω ∈ A
    · rw [Set.indicator_of_mem hw]
      exact Real.exp_le_exp.mpr (neg_le_neg (hw n))
    · rw [Set.indicator_of_not_mem hw]
      exact (Real.exp_pos _).le
  have hu : μ.real A * Real.exp (-(m : ℝ)) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat hle
  have hz : μ.real A = 0 := by
    have hw := le_antisymm hu (mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
    exact (mul_eq_zero.mp hw).resolve_right (Real.exp_ne_zero _)
  have hnull : μ A = 0 := (measureReal_eq_zero_iff).mp hz
  rw [ae_iff]
  simpa only [not_not, A] using hnull

/-- The cutoff p > 1 is genuine. The sequence is almost surely not in ℓ¹. -/
theorem not_l1_ae : ∀ᵐ ω ∂μ, ¬ Summable (fun j => ‖X j ω‖) := by
  filter_upwards [ae_all_iff.mpr (not_bounded h)] with ω hω
  intro hsum
  obtain ⟨b, hb⟩ := hsum.of_norm.hasSum.tendsto_sum_nat.bddAbove_range
  obtain ⟨m, hm⟩ := exists_nat_gt b
  exact hω m fun n => (hb (mem_range_self n)).trans hm.le


/-- The ordinary sum diverges to infinity, using positivity and the ℓ¹ exclusion. -/
theorem diverges_ae :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, X j ω) atTop atTop := by
  filter_upwards [positive_ae h, not_l1_ae h] with ω hp hns
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => (hp j).le)).mp
  intro hs
  exact hns (hs.congr fun j => (Real.norm_of_nonneg (hp j).le).symm)

end Window.Extremes
