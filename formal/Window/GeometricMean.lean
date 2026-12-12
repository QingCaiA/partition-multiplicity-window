import Window.Localization
import Window.SizeLower
import Window.Local
import Window.PrefixVariance
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The centering estimate from Section 1

Exchange the part-size and power indices in a nonnegative double series.
Each inner sum is exp(x)/(exp(x)-1)^2 at x=t(k+1). We bound the difference
from 1/x^2 by a telescoping term and sum the main term via the Basel identity.
Finally, the one-row expectation from PrefixVariance connects the analytic
estimate with the joint law of the geometric rows.
-/

open Filter Real Window.Extremes Window.Localization
open scoped Topology
noncomputable section
namespace Window.GeometricMean
variable {t x : ℝ}

def mean (t : ℝ) : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) / (Real.exp (t * (j + 1 : ℝ)) - 1)
def kernel (x : ℝ) := Real.exp x / (Real.exp x - 1)^2
theorem kernel_nonneg (x : ℝ) : 0 ≤ kernel x := by unfold kernel; positivity

theorem exp_comparison (hx : 0 < x) :
    2 * (Real.exp x - 1) ≤ x * (Real.exp x + 1) := by
  let f := fun y : ℝ => y * (Real.exp y + 1) - 2 * (Real.exp y - 1)
  let g := fun y : ℝ => 1 + (y - 1) * Real.exp y
  have hd : ∀ y, HasDerivAt f (g y) y := by
    intro y
    convert ((hasDerivAt_id' y).mul ((Real.hasDerivAt_exp y).add_const 1)).sub
      (((Real.hasDerivAt_exp y).sub_const 1).const_mul 2) using 1
    dsimp only [g]
    ring
  have hg : ∀ y, 0 ≤ g y := by
    intro y
    have he : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    unfold g
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le]
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg hd hg
  have he := hm hx.le
  simp only [f, Real.exp_zero, zero_mul, sub_self, mul_zero, sub_zero] at he
  exact sub_nonneg.mp he

theorem kernel_loss_le_one (hx : 0 < x) : 1 / x^2 - kernel x ≤ 1 := by
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hsq := pow_le_pow_left₀ (by positivity) (exp_comparison hx) 2
  unfold kernel
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  field_simp
  rw [le_div_iff₀ (by positivity), one_mul]
  nlinarith [sq_nonneg (x * (Real.exp x - 1))]

theorem loss_bound (ht : 0 < t) (j : ℕ) :
    1 / (t * (j + 1 : ℝ))^2 - kernel (t * (j + 1 : ℝ)) ≤
      4 / t / (1 + t * j) - 4 / t / (1 + t * (j + 1 : ℝ)) := by
  let u := t * (j + 1 : ℝ)
  have hu : 0 < u := by unfold u; positivity
  have hl : t * j ≤ u := by unfold u; linarith
  have hb : 1 / u^2 - kernel u ≤ 4 / (1 + u) ^ 2 := by
    rcases le_total u 1 with h|h
    · refine (kernel_loss_le_one hu).trans ?_
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    · refine (sub_le_self _ (kernel_nonneg _)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  refine hb.trans ?_
  calc
    _ = 4 / (1+u) / (1+u) := by rw [div_div, sq]
    _ ≤ 4 / (1 + t * j) / (1+u) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by linarith)) (by positivity)
    _ = _ := by unfold u; field_simp; ring

private theorem basel (t : ℝ) :
    HasSum (fun n : ℕ => 1 / (t * (n + 1 : ℝ)) ^ 2) (Real.pi ^ 2 / 6 / t ^ 2) := by
  have h : HasSum (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
    apply (hasSum_nat_add_iff (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)^2) 1).mpr
    simpa using hasSum_zeta_two
  convert h.div_const (t^2) using 1
  funext j
  rw [Nat.cast_succ, div_div, mul_pow, mul_comm]

private theorem kernel_summable (ht : 0 < t) :
    Summable (fun k : ℕ => kernel (t * (k + 1 : ℝ))) :=
  Summable.of_nonneg_of_le (fun _ => kernel_nonneg _)
    (fun k => exp_over_sq (by positivity)) (basel t).summable

private theorem weighted (hx : 0 < x) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * q x j) (kernel x) := by
  let y := Real.exp (-x)
  have hy : ‖y‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hs : HasSum (fun j : ℕ => ((j+1 : ℕ) : ℝ) * y^(j+1)) (y/(1-y)^2) := by
    apply (hasSum_nat_add_iff (f := fun i : ℕ => (i : ℝ) * y^i) 1).mpr
    simpa using hasSum_coe_mul_geometric_of_norm_lt_one hy
  convert hs using 1
  · funext j
    dsimp [y, q]
    rw [← Real.exp_nat_mul, Nat.cast_succ]
    ring_nf
  · dsimp [kernel, y]
    rw [Real.exp_neg]
    have he := Real.exp_pos x
    have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
    field_simp
    ring

def summand (t : ℝ) (j : ℕ) := ((j : ℝ)+1) / (Real.exp (t * (j + 1 : ℝ)) - 1)


private theorem swap_aux (f : ℕ → ℕ → ℝ) (u v : ℕ → ℝ)
    (hf : ∀ i j, 0 ≤ f i j)
    (h1 : ∀ k, HasSum (f k) (u k))
    (h2 : ∀ j, HasSum (fun k => f k j) (v j)) (hu : Summable u) :
    Summable v ∧ (∑' j, v j) = ∑' k, u k := by
  have h3 : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg (f := Function.uncurry f) (fun k => hf k.1 k.2)).mpr
    exact ⟨fun k => (h1 k).summable, hu.congr (fun k => (h1 k).tsum_eq.symm)⟩
  have h4 : Summable (fun z : ℕ × ℕ => f z.2 z.1) :=
    h3.comp_injective (Equiv.prodComm ℕ ℕ).injective
  refine ⟨h4.prod.congr (fun j => (h2 j).tsum_eq), ?_⟩
  calc
    _ = ∑' j, ∑' k, f k j := tsum_congr fun j => (h2 j).tsum_eq.symm
    _ = ∑' k, ∑' j, f k j := h3.tsum_comm
    _ = _ := tsum_congr fun k => (h1 k).tsum_eq

private theorem column (ht : 0 < t) (j : ℕ) :
    HasSum (fun k : ℕ => ((j : ℝ) + 1) * q (t * (k + 1 : ℝ)) j) (summand t j) := by
  have h := (hasSum_q (show 0 < t * (j + 1 : ℝ) by positivity)).mul_left ((j : ℝ)+1)
  have he : ∀ k : ℕ, q (t * (k + 1 : ℝ)) j = q (t * (j + 1 : ℝ)) k := by
    intro k
    unfold q
    congr 1
    ring
  simp_rw [he]
  unfold summand
  simpa only [mul_one_div] using h

/-- Swap row and power indices in the nonnegative double series. -/
theorem swap (ht : 0 < t) :
    Summable (summand t) ∧ mean t = ∑' k : ℕ, kernel (t * (k + 1 : ℝ)) := by
  apply swap_aux (fun k j : ℕ => ((j : ℝ)+1) * q (t * (k+1 : ℝ)) j)
    (fun k : ℕ => kernel (t * (k + 1 : ℝ))) (summand t)
  · exact fun _ j => mul_nonneg (by positivity) (q_pos _ _).le
  · exact fun k => weighted (by positivity)
  · exact column ht
  · exact kernel_summable ht

theorem mean_bounds (ht : 0 < t) :
    0 ≤ Real.pi ^ 2 / 6 / t ^ 2 - mean t ∧
    Real.pi ^ 2 / 6 / t ^ 2 - mean t ≤ 4 / t := by
  rw [(swap ht).2]
  have h := (basel t).sub (kernel_summable ht).hasSum
  constructor
  · rw [← h.tsum_eq]
    exact tsum_nonneg (fun j => sub_nonneg.mpr (exp_over_sq (by positivity)))
  · apply le_of_tendsto h.tendsto_sum_nat
    filter_upwards with n
    let F (i : ℕ) := 4 / t / (1 + t * i)
    calc
      _ ≤ ∑ j ∈ Finset.range n, (F j - F (j+1)) := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [F, Nat.cast_succ] using loss_bound ht j
      _ = F 0 - F n := Finset.sum_range_sub' _ _
      _ ≤ 4/t := by
        have hn : 0 ≤ F n := by unfold F; positivity
        simpa only [F, Nat.cast_zero, mul_zero, add_zero, div_one] using sub_le_self (F 0) hn

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : ℕ → Ω → ℝ}

private def rowWeight (E : ℕ → Ω → ℝ) (n j : ℕ) (ω : Ω) : ℝ :=
  ((j : ℝ) + 1) * (Local.rows E n j ω : ℝ)

omit [IsProbabilityMeasure μ] in
private theorem expectation_sum {n : ℕ} (hn : 0 < n)
    (hrow : ∀ j, (∫ ω, rowWeight E n j ω ∂μ) = summand (Model.t n) j) :
    (∫ ω, Local.weight E n 0 ω ∂μ) = mean (Model.t n) := by
  have ht := Model.t_pos hn
  have hi : ∀ j, Integrable (rowWeight E n j) μ := by
    intro j
    apply Integrable.of_integral_ne_zero
    rw [hrow, summand]
    have hpos : 1 < Real.exp (Model.t n * (j+1:ℝ)) := Real.one_lt_exp_iff.mpr (by positivity)
    exact (div_pos (by positivity) (sub_pos.mpr hpos)).ne'
  have hne : ∀ j ω, ‖rowWeight E n j ω‖ = rowWeight E n j ω := by
    intro j ω
    exact Real.norm_of_nonneg (by unfold rowWeight; positivity)
  have hs : Summable (fun j => ∫ ω, ‖rowWeight E n j ω‖ ∂μ) := by
    simp_rw [hne, hrow]
    exact (swap ht).1
  have heq : Local.weight E n 0 = fun ω => ∑' j, rowWeight E n j ω := by
    funext ω
    simp only [Local.weight, rowWeight, Nat.not_lt_zero, if_false, Nat.cast_succ]
  rw [heq, ← integral_tsum_of_summable_integral_norm hi hs]
  exact tsum_congr hrow

theorem expectation (hE : RankWeak.UnitRows μ E) {n : ℕ} (hn : 0 < n) :
    (∫ ω, Local.weight E n 0 ω ∂μ) = mean (Model.t n) :=
  expectation_sum hn (PrefixVariance.term_mean hE hn)

theorem expectation_bounds (hE : RankWeak.UnitRows μ E) {n : ℕ} (hn : 0 < n) :
    0 ≤ (n : ℝ) - (∫ ω, Local.weight E n 0 ω ∂μ) ∧
    (n : ℝ) - (∫ ω, Local.weight E n 0 ω ∂μ) ≤ 4 / Model.t n := by
  rw [expectation hE hn]
  have he : Real.pi ^ 2 / 6 / Model.t n ^ 2 = n := by
    rw [← SizeLower.scale_identity hn, mul_comm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 (Model.t_pos hn).ne')
  simpa only [he] using mean_bounds (Model.t_pos hn)

/-- The full-size centering component of Local.SmallShift. -/
theorem distance_zero (hE : RankWeak.UnitRows μ E) :
    Tendsto (fun n : ℕ => Local.distance μ E n 0 (n:ℤ)) atTop (𝓝 0) := by
  have ht : Tendsto Model.eps atTop (𝓝 0) := by
    simpa only [Model.eps, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0:ℝ)).comp RankTransfer.mesh_zero
  have hr : Tendsto (fun n => 4 * Model.eps n / Real.sqrt Local.V) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using (ht.const_mul 4).div_const (Real.sqrt Local.V)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Local.distance, Int.cast_natCast]
    exact div_nonneg (mul_nonneg (by unfold Local.scale Model.eps; positivity)
      (expectation_bounds hE hn).1) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Local.distance, Int.cast_natCast]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hu := Model.t_pos hn
    have hpow : Local.scale n = Model.eps n * Model.t n := by
      unfold Local.scale Model.eps
      rw [pow_succ, Real.sq_sqrt hu.le, mul_comm]
    rw [hpow]
    exact (mul_le_mul_of_nonneg_left (expectation_bounds hE hn).2
      (by unfold Model.eps; positivity)).trans_eq (by field_simp; ring)

end Window.GeometricMean
