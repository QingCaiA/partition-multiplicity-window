import Window.Split
import Window.Kernel
import Mathlib.Probability.Variance

/-! # Mean and variance of the geometric prefix -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
namespace Window.PrefixVariance
open Window.Local Window.Model
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : ℕ → Ω → ℝ} {n : ℕ}

def term (E : ℕ → Ω → ℝ) (n j : ℕ) (ω : Ω) : ℝ :=
  ((j:ℝ) + 1) * (rows E n j ω : ℝ)

private def Y (E : ℕ → Ω → ℝ) (n j : ℕ) (ω : Ω) : ℝ := rows E n j ω

private theorem Y_L2 (hE : RankWeak.UnitRows μ E) (hn : 0 < n) (j : ℕ) :
    MemLp (Y E n j) 2 μ := by
  let X := fun ω => RankTransfer.row E ω j
  have hX : MemLp X 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hE.scaled.meas j).aestronglyMeasurable).mpr
    apply Integrable.of_integral_ne_zero
    have hh := Extremes.row_moment hE.scaled (show (0:ℝ) < 2 by norm_num) j
    simp only [Real.rpow_two] at hh
    rw [hh]
    have hp := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 2 + 1)
    positivity
  have ht := t_pos hn
  have hm : Measurable (Y E n j) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
      (Conditioning.row_measurable hE.scaled (t n) j)
  apply (hX.const_mul (t n)⁻¹).mono hm.aestronglyMeasurable
  filter_upwards [Extremes.positive_ae hE.scaled] with ω hω
  have hp : 0 ≤ X ω := (hω j).le
  change ‖(⌊X ω / t n⌋₊ : ℝ)‖ ≤ ‖(t n)⁻¹ * X ω‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),← div_eq_inv_mul,
    Real.norm_of_nonneg (div_nonneg hp ht.le)]
  exact Nat.floor_le (div_nonneg hp ht.le)

theorem term_L2 (hE : RankWeak.UnitRows μ E) (hn : 0 < n) (j : ℕ) :
    MemLp (term E n j) 2 μ :=
  (Y_L2 hE hn j).const_mul _

private theorem Y_integral (hE : RankWeak.UnitRows μ E) (hn : 0 < n) (j : ℕ)
    (g : ℕ → ℝ) (hi : Integrable (fun ω => g (rows E n j ω)) μ) :
    (∫ ω, g (rows E n j ω) ∂μ) =
      ∑' m : ℕ, (1 - Extremes.q (t n) j) * Extremes.q (t n) j ^ m * g m := by
  have hm : Measurable (rows E n j) := Conditioning.row_measurable hE.scaled _ _
  have hi' : Integrable g (μ.map (rows E n j)) :=
    (integrable_map_measure (measurable_of_countable g).aestronglyMeasurable hm.aemeasurable).mpr hi
  rw [← integral_map hm.aemeasurable hi'.aestronglyMeasurable, integral_countable' hi']
  apply tsum_congr
  intro m
  rw [map_measureReal_apply hm (measurableSet_singleton m),smul_eq_mul]
  have he : μ.real (rows E n j ⁻¹' {m}) = Localization.mass (t n) j m :=
    (Localization.rows_of_exponentials hE.scaled (t_pos hn)).prob j m
  rw [he, Localization.mass, Extremes.q, ← Real.exp_nat_mul]
  push_cast
  rw [show -(t n) * ((j+1:ℝ) * m) = (m:ℝ) * (-((j:ℝ)+1) * t n) by ring]

private theorem Y_shift (hE : RankWeak.UnitRows μ E) (hn : 0 < n) (j d : ℕ)
    (hd : 0 < d)
    (hi : Integrable (fun ω => Y E n j ω ^ d) μ)
    (hi' : Integrable (fun ω => (Y E n j ω+1) ^ d) μ) :
    (∫ ω, Y E n j ω ^ d ∂μ) = Extremes.q (t n) j *
      ∫ ω, (Y E n j ω+1) ^ d ∂μ := by
  unfold Y at *
  rw [Y_integral hE hn j (fun m => (m:ℝ)^d) hi,
    Y_integral hE hn j (fun m => ((m:ℝ)+1)^d) hi']
  let q := Extremes.q (t n) j
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (Extremes.q_pos _ _).le]
    exact Extremes.q_lt_one (t_pos hn) _
  have hs : Summable (fun m : ℕ => (1-q)*q^m*(m:ℝ)^d) := by
    refine ((summable_pow_mul_geometric_of_norm_lt_one d hq).mul_left (1-q)).congr ?_
    intro m
    ring
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, zero_pow hd.ne',mul_zero,zero_add,← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  unfold q
  ring

private theorem Y_mean (hE : RankWeak.UnitRows μ E) (hn : 0 < n) (j : ℕ) :
    (∫ ω, Y E n j ω ∂μ) = 1 / (Real.exp (t n * (j+1:ℝ)) - 1) := by
  have hi := (Y_L2 hE hn j).integrable one_le_two
  have hi' : Integrable (fun ω => Y E n j ω+1) μ := hi.add (integrable_const _)
  have h := Y_shift hE hn j 1 (by decide) (by simpa using hi) (by simpa using hi')
  simp only [pow_one, integral_add hi (integrable_const 1),integral_const,
    measureReal_univ_eq_one,smul_eq_mul,one_mul,Extremes.q,
    show -((j:ℝ)+1) * t n = -(t n * (j+1:ℝ)) by ring,Real.exp_neg] at h
  have hpos : 0 < t n * (j+1:ℝ) := mul_pos (t_pos hn) (by positivity)
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
  rw [eq_div_iff hp.ne']
  rw [← div_eq_inv_mul, eq_div_iff (Real.exp_pos _).ne'] at h
  linarith

theorem term_mean (hE : RankWeak.UnitRows μ E) (hn : 0 < n) (j : ℕ) :
    (∫ ω, term E n j ω ∂μ) = ((j:ℝ)+1) / (Real.exp (t n * (j+1:ℝ)) - 1) := by
  change (∫ ω, ((j:ℝ)+1) * Y E n j ω ∂μ) = _
  rw [integral_const_mul, Y_mean hE hn j,mul_one_div]

private theorem Y_variance (hE : RankWeak.UnitRows μ E) (hn : 0 < n) (j : ℕ) :
    variance (Y E n j) μ =
      Real.exp (t n * (j+1:ℝ)) / (Real.exp (t n * (j+1:ℝ)) - 1)^2 := by
  have h2 := Y_L2 hE hn j
  have hi := h2.integrable one_le_two
  have hi' : MemLp (fun ω => Y E n j ω + 1) 2 μ := h2.add (memLp_const _)
  have h := Y_shift hE hn j 2 (by decide) h2.integrable_sq hi'.integrable_sq
  have hsum : ∀ w : ℝ, (w+1)^2 = w^2 + 2*w + 1 := by intro w; ring
  have hii : Integrable (fun ω => Y E n j ω ^ 2 + 2 * Y E n j ω) μ :=
    h2.integrable_sq.add (hi.const_mul _)
  simp only [hsum,integral_add hii (integrable_const 1),
    integral_add h2.integrable_sq (hi.const_mul 2),integral_const_mul,
    integral_const,measureReal_univ_eq_one,smul_eq_mul,one_mul,Extremes.q,
    show -((j:ℝ)+1) * t n = -(t n * (j+1:ℝ)) by ring,Real.exp_neg,Y_mean hE hn j] at h
  rw [← div_eq_inv_mul, eq_div_iff (Real.exp_pos _).ne'] at h
  have hpos : 0 < t n * (j+1:ℝ) := mul_pos (t_pos hn) (by positivity)
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
  rw [variance_def' h2, Y_mean hE hn j]
  simp only [Pi.pow_apply]
  field_simp at h ⊢
  linarith

theorem term_variance_le (hE : RankWeak.UnitRows μ E) (hn : 0 < n) (j : ℕ) :
    variance (term E n j) μ ≤ 1 / (t n)^2 := by
  change variance (fun ω => ((j:ℝ)+1) * Y E n j ω) μ ≤ _
  rw [variance_mul, Y_variance hE hn j]
  have ht := t_pos hn
  have hp : 0 < t n * (j+1:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left (Localization.exp_over_sq hp) (sq_nonneg _)).trans ?_
  exact le_of_eq (by field_simp; ring)

omit [MeasurableSpace Ω] in
private theorem front_eq (E : ℕ → Ω → ℝ) (n : ℕ) :
    (fun ω => (frontSum E n ω : ℝ)) = ∑ j ∈ Finset.range (RankTransfer.J n), term E n j := by
  funext ω
  simp only [frontSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Finset.sum_apply,term]

theorem front_L2 (hE : RankWeak.UnitRows μ E) (n : ℕ) :
    MemLp (fun ω => (frontSum E n ω : ℝ)) 2 μ := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [frontSum,RankTransfer.J,eps,t]
  rw [front_eq]
  exact memLp_finset_sum' _ (fun i _ => term_L2 hE hn i)

theorem front_variance_le (hE : RankWeak.UnitRows μ E) (hn : 0 < n) :
    variance (fun ω => (frontSum E n ω : ℝ)) μ ≤ RankTransfer.J n / (t n)^2 := by
  have hind : iIndepFun (term E n) μ :=
    (Conditioning.row_independent hE.scaled (t n)).comp
      (fun (j m : ℕ) => ((j:ℝ)+1) * (m:ℝ)) (fun j => measurable_of_countable _)
  rw [front_eq, IndepFun.variance_sum (fun j _ => term_L2 hE hn j)
    (fun _ _ _ _ h => hind.indepFun h)]
  refine (Finset.sum_le_sum (fun j _ => term_variance_le hE hn j)).trans ?_
  rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul,mul_one_div]

theorem normalized_cutoff :
    Tendsto (fun n => t n * RankTransfer.J n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => H n ^ 3 * eps n) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℝ) (1/2) (by norm_num)).comp
      Kernel.tendsto_H
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have ht := t_pos hn
    have e : Real.exp (-(1/2)*H n) = eps n := by
      rw [H,one_div (t n),Real.log_inv,show -(1/2)* -Real.log (t n) =
        Real.log (t n) / 2 by ring,Real.exp_half,Real.exp_log ht]
      rfl
    change H n ^ (3:ℝ) * Real.exp (-(1/2)*H n) = _
    rw [e,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hu : Tendsto (fun n => H n ^ 3 * eps n + t n) atTop (𝓝 0) := by
    simpa using hl.add RankTransfer.mesh_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact mul_nonneg (t_pos hn).le (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hp := H_pos hn
    have ht := t_pos (by omega : 0 < n)
    have hd : 0 < eps n := Real.sqrt_pos.mpr ht
    have he : eps n ^ 2 = t n := Real.sq_sqrt ht.le
    refine (mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ H n ^ 3 / eps n)).le ht.le).trans ?_
    rw [← he]
    exact le_of_eq (by field_simp; ring)

theorem normalized_variance (hE : RankWeak.UnitRows μ E) :
    Tendsto (fun n => scale n ^ 2 * variance (fun ω => (frontSum E n ω : ℝ)) μ)
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds normalized_cutoff
  · exact Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (variance_nonneg _ _)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    refine (mul_le_mul_of_nonneg_left (front_variance_le hE hn) (sq_nonneg _)).trans ?_
    have he : scale n ^ 2 = t n ^ 3 := by
      rw [scale,← pow_mul, Nat.mul_comm, pow_mul, eps,Real.sq_sqrt (t_pos hn).le]
    rw [he]
    have ht := t_pos hn
    exact le_of_eq (by field_simp; ring)

private theorem affine_variance {X : Ω → ℝ} (hX : MemLp X 2 μ) (a b : ℝ) :
    (∫ ω, (a-b*X ω)^2 ∂μ) =
      (a-b*(∫ ω, X ω ∂μ))^2 + b^2 * variance X μ := by
  have h := hX.integrable one_le_two
  have he (z : ℝ) : (a-b*z)^2 = (a^2 - (2*a*b)*z) + b^2*z^2 := by ring
  have hi : Integrable (fun ω => a^2 - (2*a*b)*X ω) μ :=
    (integrable_const _).sub (h.const_mul _)
  simp_rw [he]
  rw [integral_add hi (hX.integrable_sq.const_mul _),
    integral_sub (integrable_const _) (h.const_mul _),
    integral_const_mul,integral_const_mul,integral_const,measureReal_univ_eq_one,
    one_smul,variance_def' hX]
  simp only [Pi.pow_apply]
  ring

private theorem shifted_eq (μ : Measure Ω) (E : ℕ → Ω → ℝ) (n : ℕ) :
    shifted μ E n = fun ω => distance μ E n (RankTransfer.J n) (n:ℤ)
      - (scale n / Real.sqrt V) * (frontSum E n ω : ℝ) := by
  funext ω
  simp only [shifted, distance,Int.cast_sub,Int.cast_natCast]
  ring

theorem shifted_integrable_sq (hE : RankWeak.UnitRows μ E) (n : ℕ) :
    Integrable (fun ω => (shifted μ E n ω)^2) μ := by
  rw [shifted_eq]
  exact ((memLp_const _).sub ((front_L2 hE n).const_mul _)).integrable_sq

theorem shifted_second_moment (hE : RankWeak.UnitRows μ E) (hn : 0 < n)
    (hfull : Integrable (weight E n 0) μ) :
    (∫ ω, (shifted μ E n ω)^2 ∂μ) =
      (distance μ E n 0 (n:ℤ))^2 +
        (scale n ^ 2 * variance (fun ω => (frontSum E n ω : ℝ)) μ) / V := by
  let X := fun ω => (frontSum E n ω : ℝ)
  have hx : Integrable X μ := (front_L2 hE n).integrable one_le_two
  have he : (∫ ω, weight E n (RankTransfer.J n) ω ∂μ) =
      (∫ ω, weight E n 0 ω ∂μ) - ∫ ω, X ω ∂μ := by
    rw [← integral_sub hfull hx]
    apply integral_congr_ae
    filter_upwards [weight_split hE hn] with ω hw
    simp only [X,hw,add_sub_cancel_right]
  rw [shifted_eq, affine_variance (front_L2 hE n)]
  have hV : 0 ≤ V := by unfold V; positivity
  unfold distance
  rw [he,div_pow,Real.sq_sqrt hV]
  unfold X
  ring

theorem smallShift_of_mean (hE : RankWeak.UnitRows μ E)
    (hcent : Tendsto (fun n => distance μ E n 0 (n:ℤ)) atTop (𝓝 0))
    (hint : ∀ᶠ n in atTop, Integrable (weight E n 0) μ) :
    SmallShift μ E := by
  refine ⟨hcent,shifted_integrable_sq hE, ?_⟩
  have hl := (hcent.pow 2).add ((normalized_variance hE).div_const V)
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),hint] with n hn hi
  exact (shifted_second_moment hE hn hi).symm

theorem smallShift (hE : RankWeak.UnitRows μ E) (hll : LocalLimit μ E)
    (hcent : Tendsto (fun n => distance μ E n 0 (n:ℤ)) atTop (𝓝 0)) :
    SmallShift μ E := by
  obtain ⟨_,_,hev⟩ := hll
  exact smallShift_of_mean hE hcent (hev.mono fun _ h => (h 0 (Or.inl rfl)).1)

end Window.PrefixVariance
