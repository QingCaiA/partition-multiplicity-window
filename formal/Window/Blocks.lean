import Window.BlocksRank

/-!
The analytic critical field can be tested on the middle rows alone.
Both the very early and the late rows are discarded after centering.
Their combined variance is bounded by the harmonic mass in BlocksData.
-/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Classical
namespace Window.Blocks
open Window.Model Window.UnitModel Window.Deletion Window.Fourier Window.Estimates

variable {n : ℕ}

theorem term_L2 (n : ℕ) (z : ℂ) (j : ℕ) : MemLp (term n z j) 2 μ := by
  have hm : Measurable (term n z j) :=
    (measurable_of_countable (rowWeight n z)).comp
      (Conditioning.row_measurable unit_rows.scaled _ j)
  refine MemLp.of_bound hm.aestronglyMeasurable
    (∑ m ∈ Finset.Icc 1 n, ‖(m:ℂ)^exponent n z‖) (Eventually.of_forall fun ω => ?_)
  unfold term rowWeight
  split
  · rename_i hj
    exact Finset.single_le_sum (f := fun m : ℕ => ‖(m:ℂ)^exponent n z‖)
      (fun _ _ => norm_nonneg _) hj
  · rw [norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem term_indep (n : ℕ) (z : ℂ) : iIndepFun (term n z) μ :=
  (Conditioning.row_independent unit_rows.scaled (t n)).comp
    (fun _ => rowWeight n z) (fun _ => measurable_of_countable _)

private theorem term_bound (hn : 0 < n) (hh : 1 ≤ H n) (z : ℂ) (j : ℕ) :
    (∫ ω, ‖term n z j ω‖^2 ∂μ) ≤
      (Real.exp (8*‖z‖) / t n) * ((j:ℝ)+1)⁻¹ := by
  let X := fun ω => RankTransfer.row E ω j
  have hm : (∫ ω, ‖X ω‖ ∂μ) = 1 / ((j:ℝ)+1) := by
    simpa only [X, Real.rpow_one, show Real.Gamma (1+1) = 1 by norm_num,
      one_mul] using Extremes.row_moment unit_rows.scaled (by norm_num : (0:ℝ)<1) j
  have hi : Integrable (fun ω => ‖X ω‖) μ :=
    Integrable.of_integral_ne_zero (by rw [hm]; positivity)
  have ht := t_pos hn
  have hq := term_L2 n z j
  refine (integral_mono_ae ((memLp_two_iff_integrable_sq_norm
    hq.aestronglyMeasurable).mp hq) (hi.const_mul (Real.exp (8*‖z‖)/t n)) ?_).trans_eq ?_
  · filter_upwards [Extremes.positive_ae unit_rows.scaled] with ω hω
    have hx : 0 ≤ X ω := (hω j).le
    unfold term rowWeight
    split
    · rename_i h
      have hf : (Local.rows E n j ω : ℝ) ≤ X ω / t n :=
        Nat.floor_le (div_nonneg hx ht.le)
      refine (Occupancy.power_bound hh (le_refl _) h).trans ?_
      rw [Real.norm_of_nonneg hx,div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
    · rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
      positivity
  · rw [integral_const_mul,hm,one_div]

theorem block_L2 (n : ℕ) (z : ℂ) (s : Finset ℕ) : MemLp (block n z s) 2 μ :=
  ((memLp_finset_sum s (fun j _ => term_L2 n z j)).sub (memLp_const _)).const_mul _

theorem block_eq (hh : 1 ≤ H n) (z : ℂ) (ω : ℕ → ℝ) :
    centeredRows μ E n ω z - analytic n z ω = block n z (outer n) ω := by
  let S := fun s : Finset ℕ => fun w => ∑ j ∈ s, term n z j w
  have hi (s : Finset ℕ) : Integrable (S s) μ :=
    integrable_finset_sum s fun j _ => (term_L2 n z j).integrable one_le_two
  have hsub : middle n ⊆ Finset.range (K n) :=
    fun _ h => Finset.mem_range.mpr ((Finset.mem_Ico.mp h).2.trans_le (k_le hh))
  have he (w) : rowSum E n z w = S (outer n) w + S (middle n) w :=
    (Finset.sum_sdiff hsub).symm
  simp_rw [centeredRows,he]
  rw [integral_add (hi _) (hi _)]
  unfold analytic block
  unfold S
  ring

private theorem outer_bound (hn : 2 ≤ n) (hh : 1 ≤ H n) (z : ℂ) :
    (∫ ω, ‖block n z (outer n) ω‖^2 ∂μ) ≤
      Real.exp (8*‖z‖) * ((∑ j ∈ outer n, ((j:ℝ)+1)⁻¹) / H n) := by
  have hn' : 0 < n := by omega
  have ht := t_pos hn'
  have hH := H_pos hn
  have hv := Moment.variance_bound (term_indep n z) (term_L2 n z) (outer n)
  have hs := Finset.sum_le_sum (s := outer n) fun j _ => term_bound hn' hh z j
  simp only [block, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (div_nonneg ht.le hH.le),
    integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hv.trans hs) (div_nonneg ht.le hH.le)).trans_eq ?_
  rw [← Finset.mul_sum]
  field_simp
  ring

private theorem norm_mean {X : (ℕ → ℝ) → ℂ} (hi : MemLp X 2 μ) {b : ℝ}
    (hb : (∫ ω, ‖X ω‖^2 ∂μ) ≤ b) :
    (∫ ω, ‖X ω‖ ∂μ) ≤ Real.sqrt b := by
  have hv := variance_nonneg (fun ω => ‖X ω‖) μ
  rw [variance_def' hi.norm] at hv
  exact Real.le_sqrt_of_sq_le ((sub_nonneg.mp hv).trans hb)

theorem analytic_integrable (z : ℂ) :
    ∀ᶠ n in atTop, Integrable (fun ω => ‖F μ E n ω z - analytic n z ω‖) μ := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hX := Occupancy.distinctSum_L2 unit_rows hn z
  have hF : MemLp (fun ω => F μ E n ω z) 2 μ :=
    (hX.sub (memLp_const _)).const_mul _
  exact ((hF.sub (block_L2 n z (middle n))).integrable one_le_two).norm

/-- Removing the low and high indices leaves the same analytic law. -/
theorem analytic_error (z : ℂ) :
    Tendsto (fun n => ∫ ω, ‖F μ E n ω z - analytic n z ω‖ ∂μ) atTop (𝓝 0) := by
  have hd := (Kernel.tendsto_H.const_div_atTop (16*Real.exp (8*‖z‖))).sqrt
  have hb := (discarded_mass.const_mul (Real.exp (8*‖z‖))).sqrt
  rw [Real.sqrt_zero] at hd
  rw [mul_zero,Real.sqrt_zero] at hb
  have hu := hd.add hb
  rw [zero_add] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
    ?_ hu
  filter_upwards [analytic_integrable z,eventually_ge_atTop 2,
    Kernel.tendsto_H.eventually (eventually_ge_atTop 1)] with n hi hn hh
  let U := fun ω => F μ E n ω z - centeredRows μ E n ω z
  have hD := Deletion.normalized unit_rows hn hh (le_refl ‖z‖)
  have hF : MemLp (fun ω => F μ E n ω z) 2 μ :=
    ((Occupancy.distinctSum_L2 unit_rows (show 0 < n by omega) z).sub
      (memLp_const _)).const_mul _
  have hS : MemLp (fun ω => centeredRows μ E n ω z) 2 μ :=
    ((rowSum_L2 unit_rows n z).sub (memLp_const _)).const_mul _
  have hU : MemLp U 2 μ := hF.sub hS
  have hV := block_L2 n z (outer n)
  have hI := (hU.integrable one_le_two).norm
  have hJ := (hV.integrable one_le_two).norm
  refine (integral_mono hi (hI.add hJ) ?_).trans ?_
  · intro ω
    change ‖F μ E n ω z - analytic n z ω‖ ≤ ‖U ω‖ + ‖block n z (outer n) ω‖
    rw [← block_eq hh]
    exact norm_sub_le_norm_sub_add_norm_sub _ (centeredRows μ E n ω z) _
  · refine (integral_add hI hJ).trans_le ?_
    exact add_le_add (norm_mean hU hD.2) (norm_mean hV (outer_bound hn hh z))

theorem analyticPhase_error {D : ℕ} (x c : Fin D → ℝ) :
    Tendsto (fun n => ∫ ω, ‖wave (∑ i, c i * (F μ E n ω (x i:ℂ)).re) -
        wave (analyticPhase x c n ω)‖ ∂μ) atTop (𝓝 0) := by
  let err (i : Fin D) (n : ℕ) (ω : ℕ → ℝ) :=
    2 * ‖c i‖ * ‖F μ E n ω (x i) - analytic n (x i) ω‖
  have he (i : Fin D) : Tendsto (fun n => ∫ ω, err i n ω ∂μ) atTop (𝓝 0) := by
    simp only [err, integral_const_mul]
    simpa only [mul_zero] using (analytic_error (x i : ℂ)).const_mul (2 * ‖c i‖)
  have hb : Tendsto (fun n => ∑ i, ∫ ω, err i n ω ∂μ) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _ => he i)
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    integral_nonneg fun _ => norm_nonneg _) ?_ hb
  have hi : ∀ᶠ n in atTop, ∀ i, Integrable (err i n) μ :=
    eventually_all.mpr fun i => (analytic_integrable (x i)).mono fun n h => h.const_mul _
  filter_upwards [hi,eventually_gt_atTop 0] with n hn hn'
  let f := fun ω => ∑ i, c i * (F μ E n ω (x i:ℂ)).re
  let g := analyticPhase x c n
  have hfm : Measurable f := Finset.measurable_sum _ fun i _ =>
    (Complex.continuous_re.measurable.comp (Approx.f_meas unit_rows hn' _)).const_mul _
  have hgm : Measurable g :=
    (analyticPhase_past x c n).meas (Localization.rows_of_exponentials unit_rows.scaled (t_pos hn'))
  have hi' (y : (ℕ → ℝ) → ℝ) (hy : Measurable y) :
      Integrable (fun ω => wave (y ω)) μ :=
    (integrable_const (1:ℝ)).mono' (wave_continuous.measurable.comp hy).aestronglyMeasurable
      (Eventually.of_forall fun ω => (wave_norm _).le)
  rw [← integral_finset_sum Finset.univ (fun i _ => hn i)]
  refine integral_mono ((hi' f hfm).sub (hi' g hgm)).norm
    (integrable_finset_sum _ (fun i _ => hn i)) (fun ω => ?_)
  refine (Samples.wave_lipschitz (f ω) (g ω)).trans ?_
  unfold f g analyticPhase
  rw [← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _)
    (by positivity)

end Window.Blocks
