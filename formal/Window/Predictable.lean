import Window.PredictableBounds

/-!
A variance estimate for the predicted quadratic variation. Each of its two
row statistics is a weighted sum of missing-bin indicators. Applying the
negative-correlation estimate to their complements controls each row.
A deterministic Cauchy–Schwarz bound then controls the cross-row terms.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Classical
namespace Window.Predictable
open Window.Localization Window.Deletion
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M : ℕ → Ω → ℕ} {t : ℝ} {s : Finset ℕ} {w : ℕ → ℝ}
variable {j J : ℕ} {B : ℝ}

private theorem variance_center {X : Ω → ℝ} (hX : MemLp X 2 μ) (c : ℝ) :
    variance X μ ≤ ∫ ω, (X ω - c)^2 ∂μ := by
  rw [variance_def' hX]
  have hI := hX.integrable one_le_two
  have hq : Integrable (fun ω => X ω ^ 2 - (2*c)*X ω) μ :=
    hX.integrable_sq.sub (hI.const_mul _)
  have he (ω) : (X ω - c)^2 = X ω ^ 2 - (2*c)*X ω + c^2 := by ring
  simp_rw [he, Pi.pow_apply]
  rw [integral_add hq (integrable_const _), integral_sub hX.integrable_sq
    (hI.const_mul _), integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  nlinarith [sq_nonneg ((∫ ω, X ω ∂μ)-c)]

private theorem nonlinear {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hb : ∀ ω, |Y ω| ≤ B) (h : MemLp (fun ω => X ω - (Y ω)^2) 2 μ) :
    variance (fun ω => X ω - (Y ω)^2) μ ≤
      2 * variance X μ + (8 * B^2) * variance Y μ := by
  let x := ∫ ω, X ω ∂μ
  let y := ∫ ω, Y ω ∂μ
  have hy : |y| ≤ B := by
    change ‖∫ ω, Y ω ∂μ‖ ≤ _
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := Y) (C := B)
      (Eventually.of_forall hb)
  have hi : Integrable (fun ω => (X ω - x)^2) μ :=
    (hX.sub (memLp_const x)).integrable_sq
  have hj : Integrable (fun ω => (Y ω - y)^2) μ :=
    (hY.sub (memLp_const y)).integrable_sq
  have hk : Integrable (fun ω => (X ω - (Y ω)^2 - (x - y^2))^2) μ :=
    (h.sub (memLp_const _)).integrable_sq
  refine (variance_center h (x-y^2)).trans ?_
  rw [variance_eq_integral hX.aestronglyMeasurable.aemeasurable,
    variance_eq_integral hY.aestronglyMeasurable.aemeasurable,
    ← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul 2) (hj.const_mul (8 * B^2))]
  refine integral_mono hk ((hi.const_mul _).add (hj.const_mul _)) fun ω => ?_
  have hv : (Y ω + y)^2 ≤ (2*B)^2 := by
    rw [← sq_abs (Y ω+y)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans
      ((add_le_add (hb ω) hy).trans_eq (two_mul B).symm)) 2
  have hu : ((Y ω)^2 - y^2)^2 ≤ (Y ω-y)^2 * (2*B)^2 := by
    rw [sq_sub_sq, mul_comm (Y ω + y),mul_pow]
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  change (X ω - (Y ω)^2 - (x - y^2))^2 ≤ 2*(X ω - x)^2 + 8*B^2*(Y ω-y)^2
  nlinarith only [hu,sq_nonneg (X ω-x + ((Y ω)^2-y^2))]

private def missingSum (M : ℕ → Ω → ℕ) (j : ℕ) (s : Finset ℕ)
    (w : ℕ → ℝ) (ω : Ω) := ∑ m ∈ s, miss M j m ω * w m

omit [MeasurableSpace Ω] in
private theorem missing_eq (M : ℕ → Ω → ℕ) (j : ℕ) (s : Finset ℕ)
    (w : ℕ → ℝ) (ω : Ω) :
    missingSum M j s w ω = (∑ m ∈ s, w m) - Occupancy.weighted M j s w ω := by
  rw [missingSum, Occupancy.weighted,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [miss,Set.indicator_apply,Occupancy.hit_iff]
  split <;> simp

variable (h : GeometricRows μ M t)
include h

theorem past_L2 {X : Ω → ℝ} (hX : Past M j X) : MemLp X 2 μ := by
  obtain ⟨C,hC⟩ := hX.bdd
  exact MemLp.of_bound (hX.meas h).aestronglyMeasurable C (Eventually.of_forall hC)

private theorem missing_L2 (j : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    MemLp (missingSum M j s w) 2 μ := by
  refine past_L2 h (j := j) ?_
  exact Past.sum (A := fun m ω => miss M j m ω * w m) fun m _ =>
    (miss_past M j m).mul (Past.const _)

private theorem missing_bound (j : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    variance (missingSum M j s w) μ ≤ 2 * ∑ m ∈ s, w m ^ 2 := by
  have hh := Occupancy.weighted_L2 h j s w
  let x := ∫ ω, Occupancy.weighted M j s w ω ∂μ
  refine (variance_center (missing_L2 h j s w) ((∑ m ∈ s, w m) - x)).trans ?_
  have he (ω) : (missingSum M j s w ω - ((∑ m ∈ s, w m) - x))^2 =
      (Occupancy.weighted M j s w ω - x)^2 := by
    rw [missing_eq]
    ring
  simp_rw [he]
  unfold x
  rw [← variance_eq_integral hh.aestronglyMeasurable.aemeasurable]
  refine (Occupancy.weighted_bound h j s w).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
    mul_le_of_le_one_right (sq_nonneg _) measureReal_le_one) (by norm_num)

private theorem mass_sq (hj : j < J) (s : Finset ℕ) :
    (∑ m ∈ s, (mass t j m)^2) ≤ t * J := by
  have ht := h.pos
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity : 0 ≤ t * J) (mass_sum_le h j s))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right ((mass_le ht j m).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.succ_le_of_lt hj)) ht.le))
    (mass_nonneg ht j m)

private theorem scaled_missing (hj : j < J) (hw : ∀ m ∈ s, |w m| ≤ B) :
    variance (missingSum M j s (fun m => w m * mass t j m)) μ ≤
      2 * (B^2 * (t * J)) := by
  refine (missing_bound h j s _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_sq h hj s) (sq_nonneg B))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw m hm) 2) (sq_nonneg _)

theorem row_variance (hj : j < J) (hb : 0 ≤ B) (hw : ∀ m ∈ s, |w m| ≤ B) :
    variance (rowVar M t s (weighted M t 0 J w) j) μ ≤ 20 * B^4 * (t * J) := by
  let b m := w m * survive t (j+1) J m
  let X := missingSum M j s (fun m => (b m)^2 * mass t j m)
  let Y := missingSum M j s (fun m => b m * mass t j m)
  have hbw (m) (hm : m ∈ s) : |b m| ≤ B := by
    obtain ⟨h₁,h₂⟩ := survive_bounds h (j+1) J m
    unfold b
    rw [abs_mul, abs_of_nonneg h₁]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₂).trans (hw m hm)
  have hb2 (m) (hm : m ∈ s) : |(b m)^2| ≤ B^2 := by
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbw m hm) _
  have he (m) (ω) : weighted M t 0 J w j m ω = miss M j m ω * b m := by
    simp only [weighted,coeff,early,Nat.not_lt_zero,if_false,sub_zero,b]
    ring
  have hy (ω) : Y ω = ∑ m ∈ s, weighted M t 0 J w j m ω * mass t j m := by
    simp only [Y,missingSum,he,mul_assoc]
  have hx (ω) : X ω = ∑ m ∈ s, weighted M t 0 J w j m ω ^ 2 * mass t j m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [he,mul_pow]
    unfold miss
    split <;> simp
  have hid : rowVar M t s (weighted M t 0 J w) j = (fun ω => X ω - (Y ω)^2) := by
    funext ω
    rw [hx,hy,rowVar]
  have hY (ω) : |Y ω| ≤ B := by
    rw [hy]
    exact weighted_abs h hb (b := fun m => weighted M t 0 J w j m ω)
      (fun m hm => (abs_weight h J j m w ω).trans (hw m hm)) j
  have hi := past_L2 h (rowVar_past (t := t) (weighted_past M t 0 J s w) j)
  rw [hid] at hi ⊢
  have hle := nonlinear (X := X) (Y := Y) (missing_L2 h j s _) (missing_L2 h j s _) hY hi
  refine hle.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (scaled_missing h hj (w := fun m => (b m)^2) hb2) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (scaled_missing h hj hbw) (by positivity : 0 ≤ 8*B^2))).trans_eq ?_
  ring

omit h in
private theorem sum_variance {X : ℕ → Ω → ℝ} (hi : ∀ j, MemLp (X j) 2 μ) (J : ℕ) :
    variance (fun ω => ∑ j ∈ Finset.range J, X j ω) μ ≤
      J * ∑ j ∈ Finset.range J, variance (X j) μ := by
  let Y (j : ℕ) ω := X j ω - ∫ η, X j η ∂μ
  have hI (j) : MemLp (Y j) 2 μ := (hi j).sub (memLp_const _)
  have hS := memLp_finset_sum (Finset.range J) (fun j _ => hI j)
  have hT := memLp_finset_sum (Finset.range J) (fun j _ => hi j)
  have he (j) : variance (X j) μ = ∫ ω, Y j ω ^ 2 ∂μ :=
    variance_eq_integral (hi j).aestronglyMeasurable.aemeasurable
  rw [variance_eq_integral hT.aestronglyMeasurable.aemeasurable,
    integral_finset_sum _ (fun j _ => (hi j).integrable one_le_two)]
  simp_rw [← Finset.sum_sub_distrib, he]
  have hb := integrable_finset_sum (Finset.range J) fun j _ => (hI j).integrable_sq
  rw [← integral_finset_sum _ (fun j _ => (hI j).integrable_sq),← integral_const_mul]
  refine integral_mono hS.integrable_sq (hb.const_mul (J:ℝ)) fun ω => ?_
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range,nsmul_eq_mul,mul_one]
    using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range J) (fun _ => (1:ℝ)) (fun j => Y j ω)

theorem variance_total (J : ℕ) (hb : 0 ≤ B) (hw : ∀ m ∈ s, |w m| ≤ B) :
    variance (total M t s (weighted M t 0 J w) J) μ ≤
      20 * B^4 * t * (J:ℝ)^3 := by
  have hi (j : ℕ) : MemLp (rowVar M t s (weighted M t 0 J w) j) 2 μ :=
    past_L2 h (rowVar_past (weighted_past M t 0 J s w) j)
  refine (sum_variance hi J).trans ?_
  have hv := Finset.sum_le_card_nsmul (Finset.range J)
    (fun j => variance (rowVar M t s (weighted M t 0 J w) j) μ)
    (20 * B^4 * (t * J)) (fun j hj => row_variance h (Finset.mem_range.mp hj) hb hw)
  rw [Finset.card_range,nsmul_eq_mul] at hv
  exact (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg J)).trans_eq (by ring)

omit h in
private theorem scale_limit :
    Tendsto (fun n => Model.t n ^ 2 * (RankTransfer.J n : ℝ)^3) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => Model.H n ^ 9 * Model.eps n) atTop (𝓝 0) := by
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (9:ℝ) (1/2)
      (by norm_num)).comp Kernel.tendsto_H
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have ht := Model.t_pos hn
    have he : Real.exp (-(1/2)*Model.H n) = Model.eps n := by
      rw [Model.H,one_div (Model.t n),Real.log_inv,
        show -(1/2)* -Real.log (Model.t n) = Real.log (Model.t n) / 2 by ring,
        Real.exp_half,Real.exp_log ht]
      rfl
    change Model.H n ^ (9:ℝ) * Real.exp (-(1/2)*Model.H n) = _
    rw [he,show (9:ℝ) = ((9:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hu := hl.const_mul 8
  rw [mul_zero] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards with n
    positivity
  filter_upwards [eventually_ge_atTop 2,Kernel.tendsto_H.eventually
    (eventually_ge_atTop 1)] with n hn hh
  have ht := Model.t_pos (show 0 < n by omega)
  have hp : 0 < Model.eps n := Real.sqrt_pos.mpr ht
  have hs : Model.eps n ^ 2 = Model.t n := Real.sq_sqrt ht.le
  have hs1 : Model.eps n ≤ 1 := Real.sqrt_le_iff.mpr
    ⟨zero_le_one, by simpa using (Model.t_lt_one hn).le⟩
  have hj : (RankTransfer.J n : ℝ) ≤ 2 * (Model.H n ^ 3 / Model.eps n) := by
    have h1 : 1 ≤ Model.H n ^ 3 / Model.eps n :=
      (one_le_div hp).mpr (hs1.trans (one_le_pow₀ hh))
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ Model.H n ^ 3 / Model.eps n)).le.trans
      (by linarith)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 3)
    (sq_nonneg _)).trans_eq ?_
  rw [← hs]
  field_simp
  ring

omit h in
theorem concentration {E : ℕ → Ω → ℝ} (hE : RankWeak.UnitRows μ E) (f : Vague.Test) :
    Tendsto (fun n => ∫ ω, |V E n f ω - ∫ η, V E n f η ∂μ| ∂μ) atTop (𝓝 0) := by
  obtain ⟨_,C,_,hc,hC,_⟩ := test_bounds f
  have hs : Tendsto (fun n =>
      Real.sqrt (20*C^4 * (Model.t n ^ 2 * (RankTransfer.J n : ℝ)^3))) atTop (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero] using (scale_limit.const_mul (20*C^4)).sqrt
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    ?_ hs
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hgeom : GeometricRows μ (Local.rows E n) (Model.t n) :=
    rows_of_exponentials hE.scaled (Model.t_pos hn)
  have hV : MemLp (V E n f) 2 μ := past_L2 hgeom
    (total_past (weighted_past _ _ _ _ _ _) (RankTransfer.J n))
  have hL := hV.sub (memLp_const (∫ η, V E n f η ∂μ))
  have h1 : (∫ ω, |V E n f ω - ∫ η, V E n f η ∂μ| ∂μ)^2 ≤ variance (V E n f) μ := by
    have hv := variance_nonneg (fun ω => |V E n f ω - ∫ η, V E n f η ∂μ|) μ
    have hL' : MemLp (fun ω => |V E n f ω - ∫ η, V E n f η ∂μ|) 2 μ := hL.norm
    rw [variance_def' hL'] at hv
    simp only [Pi.pow_apply,Pi.sub_apply,Real.norm_eq_abs,sq_abs] at hv
    rw [variance_eq_integral hV.aestronglyMeasurable.aemeasurable]
    exact sub_nonneg.mp hv
  have hw : ∀ m ∈ Finset.Icc 1 n, |weights n f m| ≤ Real.sqrt (Model.eps n) * C := by
    intro m _
    rw [weights,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hC _) (Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  refine (h1.trans (variance_total hgeom (RankTransfer.J n) (by positivity) hw)).trans_eq ?_
  have he : Real.sqrt (Model.eps n) ^ 4 = Model.t n := by
    rw [show 4 = 2 * 2 by rfl,pow_mul,Real.sq_sqrt (show 0 ≤ Model.eps n from Real.sqrt_nonneg _),
      Model.eps, Real.sq_sqrt (Model.t_pos hn).le]
  rw [mul_pow,he]
  ring

end Window.Predictable
