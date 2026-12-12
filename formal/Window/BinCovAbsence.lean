import Window.BinCovIntensity

/-! Absence probabilities and the first nonzero term of the covariance. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal Classical
namespace Window.BinCov
open Window.Model Window.Localization Window.Occupancy

def Q (n m : ℕ) := ∏ j ∈ Finset.range (RankTransfer.J n), (1-p n j m)

def Q₂ (n m l : ℕ) :=
  ∏ j ∈ Finset.range (RankTransfer.J n), (1-p n j m-p n j l)

def cross (n j m l : ℕ) :=
  p n j m * p n j l / ((1-p n j m)*(1-p n j l))

def defect (n m l : ℕ) :=
  1 - ∏ j ∈ Finset.range (RankTransfer.J n), (1-cross n j m l)

theorem p_le_one {n : ℕ} (hn : 0<n) (j m : ℕ) : p n j m ≤ 1 := by
  unfold p mass
  refine (mul_le_of_le_one_right (sub_nonneg.mpr (Extremes.q_lt_one (t_pos hn) j).le)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (t_pos hn).le) (Nat.cast_nonneg _)))).trans ?_
  exact sub_le_self _ (Extremes.q_pos _ _).le

theorem Q_bounds {n : ℕ} (hn : 0<n) (m : ℕ) : 0 ≤ Q n m ∧ Q n m ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg fun _ _ => sub_nonneg.mpr (p_le_one hn _ _)
  · exact Finset.prod_le_one (fun _ _ => sub_nonneg.mpr (p_le_one hn _ _))
      (fun _ _ => sub_le_self _ (p_nonneg hn _ _))

private theorem Q_exp {n : ℕ} (hn : 0<n) {u : ℝ} (hu : u < 1)
    {m : ℕ} (h : ∀ j, p n j m ≤ u) :
    Real.exp (-intensity1 n m / (1-u)) ≤ Q n m ∧
    Q n m ≤ Real.exp (-intensity1 n m) := by
  unfold Q intensity1
  constructor
  · rw [← Finset.sum_neg_distrib,Finset.sum_div, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) ?_
    intro j _
    have hp := h j
    have h1 := sub_pos.mpr (hp.trans_lt hu)
    apply (Real.le_log_iff_exp_le h1).mp
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1)
    have he : 1 - (1-p n j m)⁻¹ = -(p n j m / (1-p n j m)) := by
      field_simp
    rw [he,neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (p_nonneg hn _ _) (sub_pos.mpr hu) (by linarith))
  · rw [← Finset.sum_neg_distrib,Real.exp_sum]
    exact Finset.prod_le_prod (fun j _ => sub_nonneg.mpr (p_le_one hn j _))
      (fun j _ => by linarith [Real.add_one_le_exp (-p n j m)])

theorem Q_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => Q n (bin n x)) atTop (𝓝 (Real.exp (-1/x^2))) := by
  have hi := intensity1_lim hx
  have ht : Tendsto (fun n => eps n / x) atTop (𝓝 0) := by simpa using eps_lim.div_const x
  have hl := (Real.continuous_exp.tendsto _).comp
    (hi.neg.div (ht.const_sub 1) (by norm_num))
  have hu := (Real.continuous_exp.tendsto _).comp hi.neg
  simp only [sub_zero,div_one,← neg_div] at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually_lt_const zero_lt_one] with n hn he
  · exact (Q_exp hn he (p_small hn hx (right_bounds hn hx.le).1)).1
  · exact (Q_exp hn he (p_small hn hx (right_bounds hn hx.le).1)).2

private theorem union_le (s : Finset ℕ) {q : ℕ → ℝ}
    (hq : ∀ j, 0 ≤ q j) (h1 : ∀ j, q j ≤ 1) :
    1 - ∏ j ∈ s, (1-q j) ≤ ∑ j ∈ s, q j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj]
    have hp := mul_le_of_le_one_right (hq j) (Finset.prod_le_one
      (s := s) (fun i _ => sub_nonneg.mpr (h1 i)) (fun i _ => sub_le_self _ (hq i)))
    linarith

private theorem union_ge (s : Finset ℕ) {q : ℕ → ℝ}
    (hq : ∀ j, 0 ≤ q j) (h1 : ∀ j, q j ≤ 1) :
    (∑ j ∈ s, q j)/(1+∑ j ∈ s, q j) ≤ 1 - ∏ j ∈ s, (1-q j) := by
  have he : (∏ j ∈ s, (1-q j)) ≤ Real.exp (-(∑ j ∈ s, q j)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod (fun i _ => sub_nonneg.mpr (h1 i))
      (fun i _ => by linarith [Real.add_one_le_exp (-q i)])
  let b := ∑ j ∈ s, q j
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => hq _
  have hb' : 0 < 1+b := by positivity
  refine le_trans ?_ (sub_le_sub_left he 1)
  change b/(1+b) ≤ 1 - Real.exp (-b)
  rw [Real.exp_neg]
  have hl : 1+b ≤ Real.exp b := by linarith [Real.add_one_le_exp b]
  refine le_trans ?_ (sub_le_sub_left (one_div_le_one_div_of_le hb' hl) 1 |>
    (fun h => by simpa only [one_div] using h))
  exact le_of_eq (by field_simp)

theorem defect_estimate {n m l : ℕ} (hn : 0 < n) {u : ℝ} (hu : u < 1/2)
    (hm : ∀ j, p n j m ≤ u) (hl : ∀ j, p n j l ≤ u) :
    Q n m * Q n l - Q₂ n m l = Q n m * Q n l * defect n m l ∧
    intensity2 n m l / (1 + intensity2 n m l) ≤ defect n m l ∧
    defect n m l ≤ intensity2 n m l / (1-u)^2 := by
  let s := Finset.range (RankTransfer.J n)
  let q := fun j => cross n j m l
  have hp (j) : 0 < (1-p n j m)*(1-p n j l) :=
    mul_pos (by linarith [hm j]) (by linarith [hl j])
  have h0 (j) : 0 ≤ q j := div_nonneg (mul_nonneg
    (p_nonneg hn _ _) (p_nonneg hn _ _)) (hp j).le
  have h1 (j) : q j ≤ 1 := by
    change cross n j m l ≤ 1
    unfold cross
    rw [div_le_iff₀ (hp j)]
    linarith [hm j,hl j]
  have hb (j) : p n j m * p n j l ≤ q j := by
    have hmax : (1-p n j m)*(1-p n j l) ≤ 1 := by
      refine (mul_le_of_le_one_right (by linarith [hm j] : 0 ≤ 1-p n j m)
        (sub_le_self _ (p_nonneg hn _ _))).trans (sub_le_self _ (p_nonneg hn _ _))
    exact le_div_self (mul_nonneg (p_nonneg hn _ _) (p_nonneg hn _ _)) (hp j) hmax
  refine ⟨?_,?_,?_⟩
  · rw [defect,mul_sub,mul_one]
    apply congrArg (fun y : ℝ => Q n m * Q n l - y)
    unfold Q Q₂
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold cross
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (hp j).ne']
    ring
  · have hi : 0 ≤ intensity2 n m l := Finset.sum_nonneg fun _ _ =>
      mul_nonneg (p_nonneg hn _ _) (p_nonneg hn _ _)
    have hs : intensity2 n m l ≤ ∑ j ∈ s, q j := Finset.sum_le_sum (fun j _ => hb j)
    refine le_trans ?_ (union_ge s h0 h1)
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    linarith
  · refine (union_le s h0 h1).trans ?_
    rw [intensity2,Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    have hh : 0 < 1-u := by linarith
    apply div_le_div_of_nonneg_left (mul_nonneg (p_nonneg hn _ _) (p_nonneg hn _ _))
      (sq_pos_of_pos hh)
    rw [sq]
    exact mul_le_mul (by linarith [hm j]) (by linarith [hl j]) hh.le (by linarith [hm j])

def diagonal (n m : ℕ) := Q n m - Q n m ^ 2

def off (n m l : ℕ) :=
  if m = l then (0:ℝ) else (Q n m * Q n l - Q₂ n m l) / eps n

theorem diagonal_lim {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => diagonal n (bin n x)) atTop
      (𝓝 (Real.exp (-1/x^2) - Real.exp (-2/x^2))) := by
  have h := (Q_limit hx).sub ((Q_limit hx).pow 2)
  rw [sq (Real.exp _),← Real.exp_add,show -1/x^2 + -1/x^2 = -2/x^2 by ring] at h
  exact h

theorem off_lim {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x≠y) :
    Tendsto (fun n => off n (bin n x) (bin n y)) atTop
      (𝓝 (Real.exp (-1/x^2 - 1/y^2) * (2/(x+y)^3))) := by
  let a := min x y
  have ha : 0<a := lt_min hx hy
  have h1 := intensity2_lim hx hy
  let U := fun n => intensity2 n (bin n x) (bin n y)
  have h0 : Tendsto U atTop (𝓝 0) := by
    have hh := h1.mul eps_lim
    rw [mul_zero] at hh
    exact hh.congr' ((eventually_gt_atTop (0:ℕ)).mono fun n hn => div_mul_cancel₀ _ (eps_pos hn).ne')
  let v := fun n => eps n / a
  have hv : Tendsto v atTop (𝓝 0) := by simpa [v] using eps_lim.div_const a
  have hd : ∀ᶠ n in atTop,
      Q n (bin n x) * Q n (bin n y) - Q₂ n (bin n x) (bin n y) =
        Q n (bin n x) * Q n (bin n y) * defect n (bin n x) (bin n y) ∧
      U n / (1+U n) ≤ defect n (bin n x) (bin n y) ∧
      defect n (bin n x) (bin n y) ≤ U n / (1-v n)^2 := by
    filter_upwards [eventually_gt_atTop (0:ℕ),hv.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)]
      with n hn hh
    exact defect_estimate hn hh (p_small hn ha ((min_le_left _ _).trans (right_bounds hn hx.le).1))
      (p_small hn ha ((min_le_right _ _).trans (right_bounds hn hy.le).1))
  have hdlim : Tendsto (fun n => defect n (bin n x) (bin n y) / eps n) atTop
      (𝓝 (2/(x+y)^3)) := by
    have hl := h1.div (h0.const_add 1) (by norm_num)
    have hu := h1.div ((hv.const_sub 1).pow 2) (by norm_num)
    simp only [add_zero, sub_zero, one_pow, div_one] at hl hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [hd,eventually_gt_atTop (0:ℕ)] with n hh hn
      simp only [Pi.div_apply]
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right hh.2.1 (eps_pos hn).le
    · filter_upwards [hd,eventually_gt_atTop (0:ℕ)] with n hh hn
      simp only [Pi.div_apply]
      rw [div_right_comm _ (eps n) ((1-v n)^2)]
      exact div_le_div_of_nonneg_right hh.2.2 (eps_pos hn).le
  have hne' : ∀ᶠ n in atTop, bin n x ≠ bin n y := by
    have h := (right_lim hx).prodMk_nhds (right_lim hy)
    have hopen : IsOpen {p : ℝ × ℝ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
    filter_upwards [h.eventually (hopen.mem_nhds (show (x,y) ∈ _ from hne))] with n hn
    exact fun he => hn (congrArg (fun j : ℕ => eps n * j) he)
  rw [sub_eq_add_neg,← neg_div,Real.exp_add]
  refine (((Q_limit hx).mul (Q_limit hy)).mul hdlim).congr' ?_
  filter_upwards [hne',hd] with n hn h
  rw [off,if_neg hn,h.1,mul_div_assoc]

theorem off_bound {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ m l : ℕ, a ≤ eps n * m → a ≤ eps n * l →
      |off n m l| ≤ 4 * ((1/a^2)/a) := by
  have hv : Tendsto (fun n => eps n/a) atTop (𝓝 0) := by simpa using eps_lim.div_const a
  filter_upwards [eventually_gt_atTop (0:ℕ),hv.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)]
    with n hn hu
  intro m l hm hl
  have he := eps_pos hn
  have h0 : 0 ≤ intensity2 n m l := Finset.sum_nonneg fun j _ =>
    mul_nonneg (p_nonneg hn j m) (p_nonneg hn j l)
  have hp := mul_nonneg (Q_bounds hn m).1 (Q_bounds hn l).1
  have h1 := mul_le_one₀ (Q_bounds hn m).2 (Q_bounds hn l).1 (Q_bounds hn l).2
  obtain ⟨hdef,hlo,hhi⟩ := defect_estimate hn hu (p_small hn ha hm) (p_small hn ha hl)
  have hd := (div_nonneg h0 (by positivity : 0 ≤ 1 + intensity2 n m l)).trans hlo
  rw [off]
  split
  · rw [abs_zero]; positivity
  rw [hdef,abs_of_nonneg (div_nonneg (mul_nonneg hp hd) he.le)]
  refine (div_le_div_of_nonneg_right (mul_le_of_le_one_left hd h1) he.le).trans ?_
  have hh : defect n m l ≤ 4 * intensity2 n m l := by
    have hx : (1/2 : ℝ)^2 ≤ (1-eps n/a)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    exact (hhi.trans (div_le_div_of_nonneg_left h0 (by norm_num) hx)).trans_eq (by ring)
  refine (div_le_div_of_nonneg_right hh he.le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (intensity2_bound hn ha hm hl) (by norm_num)

end Window.BinCov
