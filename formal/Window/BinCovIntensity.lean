import Window.BinCovGrid

/-! The scaled one-row and two-row intensity estimates. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal Classical
namespace Window.BinCov
open Window.Model Window.Localization Window.Occupancy

def p (n j m : ℕ) := mass (t n) j m
def intensity1 (n m : ℕ) := ∑ j ∈ Finset.range (RankTransfer.J n), p n j m
def intensity2 (n m l : ℕ) := ∑ j ∈ Finset.range (RankTransfer.J n), p n j m * p n j l

theorem p_nonneg {n : ℕ} (hn : 0 < n) (j m : ℕ) : 0 ≤ p n j m :=
  mass_nonneg (t_pos hn) _ _

theorem p_small {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    {m : ℕ} (hm : a ≤ eps n * m) (j : ℕ) : p n j m ≤ eps n / a := by
  let v := t n * (j+1:ℝ)
  have hv : 0 < v := mul_pos (t_pos hn) (by positivity)
  have he := eps_pos hn
  have hg : p n j m ≤ v * Real.exp (-(v*m)) := by
    unfold p mass Extremes.q
    push_cast
    rw [show -((j:ℝ)+1) * t n = -v by unfold v; ring,
      show -t n * (((j:ℝ)+1)*m) = -(v*m) by unfold v; ring]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-v)]) (Real.exp_pos _).le
  refine hg.trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ha]
  have h₁ := mul_le_mul_of_nonneg_left hm hv.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v * m)) he.le
  linarith

theorem intensity1_bound {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    {m : ℕ} (hm : a ≤ eps n * m) : intensity1 n m ≤ 1 / a^2 := by
  have hm' : 0 < m := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, Nat.cast_zero,mul_zero] at hm
    linarith
  have ht := t_pos hn
  refine ((intensity ht hm').summable.sum_le_tsum _ (fun j _ =>
    mass_nonneg ht j m)).trans ((intensity_le ht hm').trans ?_)
  apply one_div_le_one_div_of_le (sq_pos_of_pos ha)
  have h₁ := pow_le_pow_left₀ ha.le hm 2
  rw [mul_pow,eps_sq hn] at h₁
  nlinarith [show 0 ≤ t n * (m:ℝ) by positivity]

theorem intensity2_bound {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    {m l : ℕ} (hm : a ≤ eps n * m) (hl : a ≤ eps n * l) :
    intensity2 n m l / eps n ≤ (1 / a^2) / a := by
  have he := eps_pos hn
  rw [div_le_iff₀ he]
  calc
    _ ≤ intensity1 n m * (eps n / a) := by
      rw [intensity1,Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (p_small hn ha hl j) (p_nonneg hn _ _)
    _ ≤ (1 / a^2) * (eps n/a) :=
      mul_le_mul_of_nonneg_right (intensity1_bound hn ha hm) (by positivity)
    _ = _ := by ring

private def row (n : ℕ) (x : ℝ) (j : ℕ) := p n j (bin n x) / eps n

private theorem row_eq {n : ℕ} (hn : 0 < n) (x v : ℝ) :
    row n x (idx n v) = (1 - Real.exp (-(eps n * right n v))) / eps n *
      Real.exp (-(right n v * right n x)) := by
  unfold row p mass Extremes.q right bin
  push_cast
  rw [← eps_sq hn]
  ring_nf

private theorem profile {x v : ℝ} (hx : 0 < x) (hv : 0 < v) :
    Tendsto (fun n => row n x (idx n v)) atTop (𝓝 (v * Real.exp (-(v*x)))) := by
  have h := right_lim hv
  have hh : Tendsto (fun n => Real.exp (-(eps n * right n v))) atTop (𝓝 1) := by
    simpa only [zero_mul,neg_zero,Real.exp_zero,Function.comp_def] using
      (Real.continuous_exp.tendsto _).comp (eps_lim.mul h).neg
  have hl : Tendsto (fun n => right n v * Real.exp (-(eps n * right n v))) atTop (𝓝 v) := by
    simpa only [mul_one] using h.mul hh
  have hf : Tendsto (fun n => (1 - Real.exp (-(eps n * right n v))) / eps n)
      atTop (𝓝 v) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      rw [le_div_iff₀ (eps_pos hn)]
      have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (eps n * right n v))
        (Real.exp_pos (-(eps n * right n v))).le
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h₁
      linarith
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      rw [div_le_iff₀ (eps_pos hn)]
      linarith [Real.add_one_le_exp (-(eps n * right n v))]
  exact (hf.mul ((Real.continuous_exp.tendsto _).comp (h.mul (right_lim hx)).neg)).congr'
    ((eventually_gt_atTop (0:ℕ)).mono fun n hn => (row_eq hn x v).symm)

private theorem row_dom {n : ℕ} (hn : 0 < n) (he : eps n < 1)
    {x v : ℝ} (hx : 0 < x) (hv : 0 < v) :
    ‖row n x (idx n v)‖ ≤ (v+1) * Real.exp (-x*v) := by
  have hp := eps_pos hn
  have hr := right_bounds hn hv.le
  have h0 : 0 ≤ row n x (idx n v) := div_nonneg (p_nonneg hn _ _) hp.le
  rw [Real.norm_of_nonneg h0,row_eq hn]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · rw [div_le_iff₀ hp]
    nlinarith [Real.add_one_le_exp (-(eps n * right n v))]
  · apply Real.exp_le_exp.mpr
    have hm := mul_le_mul hr.1 (right_bounds hn hx.le).1 hx.le (hv.le.trans hr.1)
    linarith

private theorem gamma {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∫ v in Ioi (0:ℝ), v^k * Real.exp (-a*v)) = k.factorial / a^(k+1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (k:ℝ))
    zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) k]) ha
  simp only [Real.rpow_one,Real.rpow_natCast,div_one,mul_one,Real.Gamma_nat_eq_factorial,
    Real.rpow_neg ha.le,Real.rpow_add ha] at h
  rw [h,pow_succ,div_eq_inv_mul]

private theorem integrable_mono {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun v => v^k * Real.exp (-a*v)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [gamma ha]
  positivity

private theorem integrable_dom {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun v => (v+1) * Real.exp (-a*v)) (Ioi 0) := by
  simpa only [pow_zero,pow_one,one_mul,add_mul,Pi.add_apply,IntegrableOn] using
    (integrable_mono ha 1).add (integrable_mono ha 0)

private theorem integrable_dom2 {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun v => (v+1)^2 * Real.exp (-a*v)) (Ioi 0) := by
  have he (v : ℝ) : (v+1)^2 * Real.exp (-a*v) = v^2 * Real.exp (-a*v) +
      2 * (v^1 * Real.exp (-a*v)) + v^0 * Real.exp (-a*v) := by ring
  simp_rw [he]
  exact ((integrable_mono ha 2).add ((integrable_mono ha 1).const_mul 2)).add
    (integrable_mono ha 0)

theorem intensity1_lim {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => intensity1 n (bin n x)) atTop (𝓝 (1/x^2)) := by
  have hg : (∫ v in Ioi (0:ℝ), v^1 * Real.exp (-x*v)) = 1/x^2 := by
    simpa using gamma hx 1
  rw [← hg]
  refine (grid_limit eps_mul_J (F := fun n => row n x) ?_ (integrable_dom hx) ?_).congr' ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    simpa only [pow_one,neg_mul,mul_comm v x] using profile hx (show 0 < v from hv)
  · filter_upwards [eventually_gt_atTop (0:ℕ),eps_lim.eventually_lt_const zero_lt_one]
      with n hn he
    exact fun v hv => row_dom hn he hx hv
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [intensity1,row,← Finset.sum_div,mul_div_cancel₀ _ (eps_pos hn).ne']

theorem intensity2_lim {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n => intensity2 n (bin n x) (bin n y) / eps n) atTop
      (𝓝 (2/(x+y)^3)) := by
  have hg : (∫ v in Ioi (0:ℝ), v^2 * Real.exp (-(x+y)*v)) = 2/(x+y)^3 := by
    simpa [Nat.factorial] using gamma (add_pos hx hy) 2
  rw [← hg]
  refine (grid_limit eps_mul_J (F := fun n j => row n x j * row n y j)
    ?_ (integrable_dom2 (add_pos hx hy)) ?_).congr' ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hp := (profile hx (show 0 < v from hv)).mul (profile hy hv)
    rw [mul_mul_mul_comm,← Real.exp_add,show -(v*x) + -(v*y) = -(x+y)*v by ring,← sq] at hp
    exact hp
  · filter_upwards [eventually_gt_atTop (0:ℕ),eps_lim.eventually_lt_const zero_lt_one]
      with n hn he
    intro v hv
    rw [norm_mul,sq,show -(x+y)*v = -x*v + -y*v by ring,Real.exp_add,mul_mul_mul_comm]
    exact mul_le_mul (row_dom hn he hx hv) (row_dom hn he hy hv) (norm_nonneg _)
      (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [intensity2, Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have he := eps_pos hn
    unfold row
    field_simp
    ring

end Window.BinCov
