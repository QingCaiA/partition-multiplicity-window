import Window.CentralRow
import Window.FourierProduct
import Window.Series

/-!
# Central frequencies for the partition weight

The one-row error is summable. Passing from finite products to the full
characteristic function gives a global cubic bound for its centered exponent.
-/

open Filter Complex Window.Fourier
open scoped Topology BigOperators
noncomputable section
namespace Window.Central

/-- Total centered remainder after removing the Gaussian quadratic term. -/
def error (n start : ℕ) (θ : ℝ) := ∑' j, rowError n start θ j

private theorem summable_row {f : ℕ × ℕ → ℝ}
    (h : Summable f) (j : ℕ) : Summable (fun k => f (j,k)) :=
  h.comp_injective (show Function.Injective (Prod.mk j : ℕ → ℕ × ℕ)
    from fun _ _ e => congrArg Prod.snd e)

theorem remainder_bound {n start : ℕ} (hn : 0 < n)
    (hs : ∀ r, r = 2 ∨ r = 3 →
      Summable (fun w : ℕ × ℕ => Series.term n start r w.1 w.2)) (θ : ℝ) :
    Summable (rowError n start θ) ∧
    ‖error n start θ‖ ≤ (4 * |θ| ^ 3) * Series.total n start 3 := by
  have h2 := hs 2 (Or.inl rfl)
  have h3 := hs 3 (Or.inr rfl)
  have hrow := fun j => rowError_le hn start θ j (summable_row h2 j) (summable_row h3 j)
  have hb := h3.prod.mul_left (4 * |θ|^3)
  have he : Summable (rowError n start θ) := Summable.of_norm_bounded _ hb hrow
  exact ⟨he, he.hasSum.norm_le_of_bounded (h3.prod.hasSum.mul_left _) hrow⟩

/-- For an arbitrary finite cutoff k, the exponential of the accumulated
logarithm is the centered finite product. All indices below start have zero
contribution. -/
private theorem finite_identity {n : ℕ} (hn : 0 < n) (start : ℕ) (θ : ℝ) (k : ℕ) :
    Complex.exp (∑ j ∈ Finset.range k, (rowError n start θ j -
      (θ:ℂ)^2 / 2 * ((∑' m, Series.term n start 2 j m : ℝ) : ℂ))) =
      (∏ j ∈ Finset.Ico start k, factor (Model.t n) θ j) *
      Complex.exp (((-θ * ∑ j ∈ Finset.Ico start k, GeometricMean.summand (Model.t n) j : ℝ) : ℂ) * I) := by
  let f := fun j => rowError n start θ j -
      (θ:ℂ)^2 / 2 * ((∑' m, Series.term n start 2 j m : ℝ) : ℂ)
  let g := fun j => rowLog (Extremes.q (Model.t n) j) (θ * ((j:ℝ)+1))
  have hset : Finset.Ico start k = (Finset.range k).filter (fun j => start ≤ j) := by
    ext j
    simp [and_comm]
  have hr : (∑ j ∈ Finset.range k, f j) = ∑ j ∈ Finset.Ico start k, f j := by
    rw [hset]
    symm
    refine Finset.sum_filter_of_ne fun j _ hj => ?_
    by_contra hlt
    have hl := lt_of_not_ge hlt
    exact hj (by simp [f, rowError, hl, Series.term])
  have he : (∑ j ∈ Finset.range k, f j) =
      ∑ j ∈ Finset.Ico start k, (g j -
        (θ:ℂ) * I * (GeometricMean.summand (Model.t n) j : ℂ)) := by
    rw [hr]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [f, rowError, if_neg (not_lt.mpr (Finset.mem_Ico.mp hj).1),
      add_sub_cancel_right, g]
  change Complex.exp (∑ j ∈ Finset.range k, f j) = _
  have hc : ∀ j, Complex.exp (g j) = factor (Model.t n) θ j :=
    fun j => rowLog_factor _ (Model.t_pos hn) θ j
  rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_add_neg, Complex.exp_add,
    Complex.exp_sum]
  simp_rw [hc]
  congr 2
  push_cast
  ring

theorem centered_identity {n start : ℕ} (hn : 0 < n)
    (hs : ∀ r, r = 2 ∨ r = 3 →
      Summable (fun w : ℕ × ℕ => Series.term n start r w.1 w.2)) (θ : ℝ)
    (hp : Tendsto (fun k => ∏ j ∈ Finset.Ico start k, factor (Model.t n) θ j)
      atTop (𝓝 (cf n start θ)))
    (hm : Tendsto (fun k => ∑ j ∈ Finset.Ico start k, GeometricMean.summand (Model.t n) j)
      atTop (𝓝 (mean n start))) :
    centered n start θ = Complex.exp (error n start θ -
      (θ:ℂ)^2 / 2 * (Series.total n start 2 : ℂ)) := by
  have h2 := (hs 2 (Or.inl rfl)).prod
  have hsum := ((remainder_bound hn hs θ).1.hasSum.sub
    ((Complex.hasSum_ofReal.mpr h2.hasSum).mul_left ((θ:ℂ)^2 / 2))).tendsto_sum_nat
  have he := Complex.continuous_exp.continuousAt.tendsto.comp hsum
  have hc := Complex.continuous_exp.continuousAt.tendsto.comp
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hm.const_mul (-θ))).mul_const I)
  refine tendsto_nhds_unique (hp.mul hc) (he.congr' ?_)
  exact Eventually.of_forall (finite_identity hn start θ)

theorem central_of_limits (start : ℕ → ℕ) (u : ℝ)
    (hs : ∀ n : ℕ, 0 < n → ∀ r, r = 2 ∨ r = 3 →
      Summable (fun w : ℕ × ℕ => Series.term n (start n) r w.1 w.2))
    (hv : Tendsto (fun n => Local.scale n ^ 2 * Series.total n (start n) 2)
      atTop (𝓝 Local.V))
    (hc : Tendsto (fun n => Local.scale n ^ 3 * Series.total n (start n) 3)
      atTop (𝓝 0)) :
    Tendsto (fun n => centered n (start n) (Local.scale n * u)) atTop
      (𝓝 (Complex.exp (((-Local.V * u^2 / 2 : ℝ) : ℂ)))) := by
  have hzero : Tendsto (fun n => error n (start n) (Local.scale n * u)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => (4 * |u|^3) * (Local.scale n ^ 3 * Series.total n (start n) 3))
        atTop (𝓝 0) := by simpa only [mul_zero] using hc.const_mul (4 * |u|^3)
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine (remainder_bound hn (hs n hn) (Local.scale n * u)).2.trans_eq ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ Local.scale n by unfold Local.scale Model.eps; positivity)]
    ring
  have hvar := Complex.continuous_ofReal.continuousAt.tendsto.comp ((hv.mul_const (u^2)).div_const 2)
  have he := Complex.continuous_exp.continuousAt.tendsto.comp (hzero.sub hvar)
  rw [show -Local.V * u^2 / 2 = -(Local.V * u^2 / 2) by ring, Complex.ofReal_neg,
    ← zero_sub]
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [centered_identity hn (hs n hn) _ (product_limit hn (start n) _) (mean_sum hn (start n))]
  simp only [Function.comp_apply]
  congr 2
  push_cast
  ring

/-- The expansion with the explicit coefficient bound, before taking limits. -/
theorem centered_expansion {n : ℕ} (hn : 0 < n) (start : ℕ) (θ : ℝ) :
    centered n start θ = Complex.exp (error n start θ -
      (θ:ℂ)^2 / 2 * (Series.total n start 2 : ℂ)) ∧
    ‖error n start θ‖ ≤ (4 * |θ| ^ 3) * Series.total n start 3 := by
  have hs : ∀ r, r = 2 ∨ r = 3 →
      Summable (fun w : ℕ × ℕ => Series.term n start r w.1 w.2) :=
    fun _ hr => Series.summable_term hn start hr
  exact ⟨centered_identity hn hs θ (product_limit hn start θ) (mean_sum hn start),
    (remainder_bound hn hs θ).2⟩

/-- Both choices of starting row in equation (2) have the same Gaussian
central characteristic function limit. The choice may depend on n. -/
theorem central_limit (start : ℕ → ℕ)
    (hs : ∀ n, start n = 0 ∨ start n = RankTransfer.J n) (u : ℝ) :
    Tendsto (fun n => centered n (start n) (Local.scale n * u)) atTop
      (𝓝 (Complex.exp (((-Local.V * u^2 / 2 : ℝ) : ℂ)))) :=
  central_of_limits start u (fun n hn _ hr => Series.summable_term hn (start n) hr)
    (Series.variance_limit hs) (Series.cubic_limit start)

end Window.Central
