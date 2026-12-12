import Window.Lattice

/-! Quantitative consequences of the now-proved lattice law, in the explicit
product probability space. The bound on the prefix likelihood is simultaneous
over all observations, including those with negative required tail size. -/
noncomputable section
open Filter MeasureTheory Real
open scoped Topology
namespace Window.Transfer
open UnitModel Local Model BinTransfer
open scoped Classical

theorem scale_mass : ∀ᶠ n in atTop, t n ^ 3 ≤ μ.real (size E n) :=
  mass_lower Fourier.local_limit (Assembly.small_shift unit_rows)

theorem likelihood_L2 :
    (∀ᶠ n in atTop, MemLp (fun ω => ratio μ E n ω - 1) 2 μ) ∧
    Tendsto (fun n => ∫ ω, (ratio μ E n ω - 1)^2 ∂μ) atTop (𝓝 0) :=
  likelihood_convergence unit_rows Fourier.local_limit (Assembly.small_shift unit_rows)

theorem prefix_change : PrefixIdentity μ E (ratio μ E) :=
  BinTransfer.prefix_identity unit_rows likelihood_L2.1

theorem ratio_bound : ∀ᶠ n in atTop, ∀ ω, 0 ≤ ratio μ E n ω ∧ ratio μ E n ω ≤ 4 := by
  have ht := peak Fourier.local_limit (Assembly.small_shift unit_rows)
  obtain ⟨e,he,hb⟩ := (show LocalLimit μ E from Fourier.local_limit)
  filter_upwards [ht.eventually (le_mem_nhds (half_lt_self height_pos)),
    he.eventually (ge_mem_nhds height_pos), hb, eventually_gt_atTop 0] with n hn hn' ha hn0
  intro ω
  refine ⟨div_nonneg measureReal_nonneg measureReal_nonneg, ?_⟩
  let a := (n:ℤ) - frontSum E n ω
  have hf := (ha _ (Or.inr rfl)).2 a
  have hs := Fourier.scale_pos hn0
  have hx : exp (-(distance μ E n (RankTransfer.J n) a)^2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hy := mul_le_of_le_one_right height_pos.le hx
  have hd : 0 < mass μ E n / scale n := lt_of_lt_of_le (half_pos height_pos) hn
  change μ.real (event E n (RankTransfer.J n) a) / mass μ E n ≤ 4
  rw [← div_div_div_cancel_right₀ hs.ne', div_le_iff₀ hd]
  change height / 2 ≤ mass μ E n / scale n at hn
  change e n ≤ height at hn'
  linarith [(abs_le.mp hf).2]

/-- The superpolynomial error bound also holds after conditioning on total size. -/
theorem conditional_localization (a : ℕ) :
    Tendsto (fun n =>
      μ.real ({ω | RankWeak.bins E n ω ≠ prefixBins E n ω} ∩ size E n) /
      μ.real (size E n) / t n ^ a) atTop (𝓝 0) := by
  have hu := BinTransfer.local_small unit_rows (a+3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) (pow_nonneg (t_pos hn).le _)
  · filter_upwards [eventually_gt_atTop 0, scale_mass] with n hn hb
    simp only [pow_add, div_div, mul_comm (t n ^ a)]
    have ht := t_pos hn
    exact (div_le_div_of_nonneg_right (measureReal_mono Set.inter_subset_left)
      (mul_nonneg measureReal_nonneg (pow_nonneg ht.le a))).trans
        (div_le_div_of_nonneg_left measureReal_nonneg (by positivity)
          (mul_le_mul_of_nonneg_right hb (pow_nonneg ht.le a)))

end Window.Transfer
