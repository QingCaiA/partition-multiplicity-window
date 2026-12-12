import Window.Gaussian
import Window.Conditioning
import Window.Localization

/-! Quantitative transfer from a Gaussian local estimate to a likelihood ratio.

Here a is the scaled full mass at n, b the scaled mass of the remaining rows
evaluated at n minus the observed prefix, and z is the centered displacement
in units of the local standard deviation. The local estimate and the prefix
variance estimate are explicit hypotheses, not conclusions of this module.
-/
open Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace Window.Likelihood

theorem profile_bound (c a b z e : ℝ) (hc : 0 < c) (ha : c/2 ≤ a)
    (h : |b - c * exp (-(z^2)/2)| ≤ e) :
    (b/a - 1)^2 ≤ (12 / c^2) * (e^2 + (a-c)^2 + c^2 * z^2) := by
  have hap : 0 < a := by linarith
  have he := abs_nonneg (b-c*exp (-(z^2)/2))
  have he2 := pow_le_pow_left₀ he h 2
  have h1 := exp_pos (-(z^2)/2)
  have h2 : exp (-(z^2)/2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have h3 := add_one_le_exp (-(z^2)/2)
  have hd : (exp (-(z^2)/2) - 1)^2 ≤ z^2 := by
    nlinarith [mul_nonneg h1.le (sub_nonneg.mpr h2)]
  rw [sq_abs] at he2
  have hsub : (b - a)^2 ≤ 3 * (e^2 + (a-c)^2 + c^2 * z^2) := by
    let d := exp (-(z^2)/2)
    have hc2 := mul_le_mul_of_nonneg_left hd (sq_nonneg c)
    have tri (u v w : ℝ) : (u + v + w)^2 ≤ 3 * (u^2 + v^2 + w^2) := by
      nlinarith [sq_nonneg (u-v), sq_nonneg (v-w), sq_nonneg (u-w)]
    have ht := tri (b-c*d) (c-a) (c*(d-1))
    dsimp [d] at ht
    nlinarith
  rw [div_sub_one hap.ne', div_pow]
  have hmult := mul_le_mul_of_nonneg_left hsub (sq_nonneg c)
  have h4 : c^2 ≤ 4*a^2 := by nlinarith
  have hn : 0 ≤ e^2 + (a-c)^2 + c^2*z^2 := by positivity
  have ht := mul_le_mul_of_nonneg_right h4 hn
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem ratio_L2 {a e : ℕ → ℝ} {b z : ℕ → Ω → ℝ} {c : ℝ}
    (hc : 0 < c) (ha : Tendsto a atTop (𝓝 c)) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ n, Measurable (b n))
    (hz : ∀ n, Integrable (fun ω => z n ω ^ 2) μ)
    (hv : Tendsto (fun n => ∫ ω, z n ω ^ 2 ∂μ) atTop (𝓝 0))
    (hprof : ∀ᶠ n in atTop, ∀ ω, |b n ω - c * exp (-(z n ω ^ 2)/2)| ≤ e n) :
    (∀ᶠ n in atTop, Integrable (fun ω => (b n ω / a n - 1)^2) μ) ∧
    Tendsto (fun n => ∫ ω, (b n ω / a n - 1)^2 ∂μ) atTop (𝓝 0) := by
  let upper := fun n ω => (12 / c^2) * (e n ^ 2 + (a n - c)^2 + c^2 * z n ω ^ 2)
  have hu (n : ℕ) : Integrable (upper n) μ :=
    ((integrable_const _).add ((hz n).const_mul (c^2))).const_mul _
  have hu' (n : ℕ) : (∫ ω, upper n ω ∂μ) =
      (12 / c^2) * (e n ^ 2 + (a n - c)^2 + c^2 * ∫ ω, z n ω ^ 2 ∂μ) := by
    unfold upper
    rw [integral_const_mul, integral_add (integrable_const _) ((hz n).const_mul _),
      integral_const, integral_const_mul]
    simp
  have hlim : Tendsto (fun n => ∫ ω, upper n ω ∂μ) atTop (𝓝 0) := by
    simp_rw [hu']
    simpa using (((he.pow 2).add ((ha.sub_const c).pow 2)).add
      (hv.const_mul (c^2))).const_mul (12 / c^2)
  have hd : ∀ᶠ n in atTop, ∀ ω, (b n ω / a n - 1)^2 ≤ upper n ω := by
    filter_upwards [ha.eventually (le_mem_nhds (half_lt_self hc)), hprof] with n hna hne
    exact fun ω => profile_bound _ _ _ _ _ hc hna (hne ω)
  have hi : ∀ᶠ n in atTop, Integrable (fun ω => (b n ω / a n - 1)^2) μ := by
    filter_upwards [hd] with n hnd
    apply (hu n).mono'
    · exact (((hb n).div_const _).sub measurable_const).pow_const _ |>.aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hnd ω
  refine ⟨hi,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_⟩
  · exact Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _
  filter_upwards [hi,hd] with n hin hdn
  exact integral_mono hin (hu n) hdn

/-- Change of measure for a sequence of square-integrable observables.
Their second moments need only be bounded, with no independence hypothesis. -/
theorem change_of_mean {L F : ℕ → Ω → ℝ} {B : ℝ}
    (hL : ∀ᶠ n in atTop, MemLp (fun ω => L n ω - 1) 2 μ)
    (herr : Tendsto (fun n => ∫ ω, (L n ω - 1)^2 ∂μ) atTop (𝓝 0))
    (hF : ∀ᶠ n in atTop, MemLp (F n) 2 μ)
    (hb : ∀ᶠ n in atTop, (∫ ω, F n ω ^ 2 ∂μ) ≤ B) :
    Tendsto (fun n => (∫ ω, L n ω * F n ω ∂μ) - ∫ ω, F n ω ∂μ)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hd
  let c := δ / (|B| + 1)
  have hc : 0 < c := div_pos hd (by positivity)
  have hδ : c * δ > 0 := by positivity
  filter_upwards [hL,hF,hb,herr.eventually (gt_mem_nhds hδ)] with n hl hf hB he
  have hi : Integrable (fun ω => (L n ω - 1) * F n ω) μ := hl.integrable_mul hf
  have hi' := hf.integrable (by norm_num)
  have eq : (∫ ω, L n ω * F n ω ∂μ) - ∫ ω, F n ω ∂μ =
      ∫ ω, (L n ω - 1) * F n ω ∂μ := by
    have hp : (fun ω => L n ω * F n ω) = fun ω => (L n ω - 1)*F n ω + F n ω := by
      funext ω
      ring
    rw [hp, integral_add hi hi', add_sub_cancel_right]
  have haux := (hl.integrable_sq.add (hf.integrable_sq.const_mul (c^2)))
  have hh : 2*c * (∫ ω, |(L n ω - 1) * F n ω| ∂μ) ≤
      (∫ ω, (L n ω - 1)^2 ∂μ) + c^2 * ∫ ω, F n ω ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hl.integrable_sq
      (hf.integrable_sq.const_mul _)]
    apply integral_mono (hi.abs.const_mul _) haux
    intro ω
    change 2*c * |(L n ω - 1) * F n ω| ≤ (L n ω - 1)^2 + c^2 * (F n ω)^2
    rw [abs_mul]
    nlinarith only [sq_nonneg (|(L n ω - 1)| - c * |F n ω|),
      sq_abs (L n ω - 1), congrArg (fun x => c^2 * x) (sq_abs (F n ω))]
  have hcb : c * B ≤ δ := by
    unfold c
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self B]) hd.le
  have hcf := mul_le_mul_of_nonneg_left hB (sq_nonneg c)
  have hδ' := mul_le_mul_of_nonneg_left hcb hc.le
  rw [Real.dist_eq, sub_zero, eq]
  refine lt_of_le_of_lt (abs_integral_le_integral_abs) ?_
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*c by positivity)
  change (∫ ω, (L n ω - 1)^2 ∂μ) < c * δ at he
  nlinarith only [he,hh,hcf,hδ']

end Window.Likelihood
