import Window.SeriesData
import Window.GeometricMean

/-!
# The quadratic and cubic coefficients in the characteristic expansion

Two secant inequalities for nonnegative series control the variance by
differences of the mean. A step of size t√t absorbs the O(1/t) error in
the mean. A coarser step t/2 is enough for the cubic term. These arguments
also establish absolute summability before any exchange of indices.
-/

noncomputable section
open Filter
open scoped Topology
namespace Window.Series
open Window.Model Window.Local Window.GeometricMean

private def freq (p : ℕ × ℕ) := ((p.1:ℝ)+1) * ((p.2:ℝ)+1)

private def raw (u : ℝ) (d : ℕ) (p : ℕ × ℕ) :=
  ((p.1:ℝ)+1) * freq p ^ d * Real.exp (-u * freq p)

private def mass (u : ℝ) (d : ℕ) := ∑' p, raw u d p

private theorem raw_nonneg (u : ℝ) (d : ℕ) (p : ℕ × ℕ) :
    0 ≤ raw u d p := by unfold raw freq; positivity

private theorem backward (u h : ℝ) (d : ℕ) (p : ℕ × ℕ) :
    h * raw u (d+1) p ≤ raw (u-h) d p - raw u d p := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (h * freq p))
    (raw_nonneg u d p)
  unfold raw at *
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add,
    show -u * freq p + h * freq p = -(u-h) * freq p by ring] at he
  rw [pow_succ]
  linarith

private theorem forward (u h : ℝ) (d : ℕ) (p : ℕ × ℕ) :
    raw u d p - raw (u+h) d p ≤ h * raw u (d+1) p := by
  have he := backward u (-h) d p
  rw [sub_neg_eq_add,neg_mul] at he
  linarith

private theorem raw_row {u : ℝ} (hu : 0 < u) (j : ℕ) :
    HasSum (fun k => raw u 0 (j,k)) (summand u j) := by
  have h := (Localization.hasSum_q (show 0 < u * ((j:ℝ)+1) by positivity)).mul_left
    ((j:ℝ)+1)
  rw [mul_one_div] at h
  convert h using 1
  funext k
  simp only [raw, freq, pow_zero, mul_one,Extremes.q]
  rw [show -u * (((j:ℝ)+1) * ((k:ℝ)+1)) = -((k:ℝ)+1) * (u * (j+1:ℝ)) by ring]

private theorem raw_summable {u : ℝ} (hu : 0 < u) (d : ℕ) : Summable (raw u d) := by
  induction d generalizing u with
  | zero =>
    apply (summable_prod_of_nonneg (f := raw u 0) (fun p => raw_nonneg _ _ p)).mpr
    exact ⟨fun j => (raw_row hu j).summable,
      (swap hu).1.congr (fun j => (raw_row hu j).tsum_eq.symm)⟩
  | succ d ih =>
    have hh : 0 < u - u/2 := by linarith
    refine Summable.of_nonneg_of_le (raw_nonneg _ _) ?_ ((ih hh).div_const (u/2))
    intro p
    rw [le_div_iff₀ (half_pos hu),mul_comm]
    exact (backward u (u/2) d p).trans (sub_le_self _ (raw_nonneg _ _ _))

private theorem mass_zero {u : ℝ} (hu : 0 < u) : mass u 0 = mean u := by
  rw [mass,(raw_summable hu 0).tsum_prod]
  exact tsum_congr fun j => (raw_row hu j).tsum_eq

private theorem mass_nonneg (u : ℝ) (d : ℕ) : 0 ≤ mass u d :=
  tsum_nonneg (raw_nonneg u d)

private theorem mass_backward {u h : ℝ} (hu : 0 < u) (hsmall : 0 < u-h) (d : ℕ) :
    h * mass u (d+1) ≤ mass (u-h) d - mass u d := by
  unfold mass
  rw [← tsum_mul_left, ← (raw_summable hsmall d).tsum_sub (raw_summable hu d)]
  exact ((raw_summable hu (d+1)).mul_left h).tsum_le_tsum (backward u h d)
    ((raw_summable hsmall d).sub (raw_summable hu d))

private theorem mass_forward {u h : ℝ} (hu : 0 < u) (hh : 0 < h) (d : ℕ) :
    mass u d - mass (u+h) d ≤ h * mass u (d+1) := by
  unfold mass
  rw [← tsum_mul_left, ← (raw_summable hu d).tsum_sub (raw_summable (add_pos hu hh) d)]
  exact ((raw_summable hu d).sub (raw_summable (add_pos hu hh) d)).tsum_le_tsum
    (forward u h d) ((raw_summable hu (d+1)).mul_left h)

private theorem term_eq (n start d j k : ℕ) :
    term n start (d+1) j k = if j < start then 0 else raw (t n) d (j,k) := by
  unfold term raw freq
  simp only [Nat.add_sub_cancel, mul_pow, pow_succ', mul_assoc]

private theorem summable_succ {n : ℕ} (hn : 0 < n) (start d : ℕ) :
    Summable (fun p : ℕ × ℕ => term n start (d+1) p.1 p.2) := by
  refine Summable.of_nonneg_of_le (fun _ => term_nonneg _ _ _ _ _) ?_
    (raw_summable (t_pos hn) d)
  intro p
  rw [term_eq]
  split
  · exact raw_nonneg _ _ _
  · exact le_rfl

/-- Absolute summability jointly in the part index and the logarithm series index. -/
theorem summable_term {n : ℕ} (hn : 0 < n) (start : ℕ) {r : ℕ} (hr : r = 2 ∨ r = 3) :
    Summable (fun p : ℕ × ℕ => term n start r p.1 p.2) := by
  rcases hr with rfl|rfl
  · exact summable_succ hn start 1
  · exact summable_succ hn start 2

theorem total_nonneg (n start r : ℕ) : 0 ≤ total n start r :=
  tsum_nonneg (fun j => tsum_nonneg (term_nonneg n start r j))

private theorem total_uncut {n : ℕ} (hn : 0 < n) (d : ℕ) :
    total n 0 (d+1) = mass (t n) d := by
  rw [mass,(raw_summable (t_pos hn) d).tsum_prod]
  simp only [total,term_eq,Nat.not_lt_zero, if_false]

private theorem total_bound {n : ℕ} (hn : 0 < n) (start d : ℕ) :
    total n start (d+1) ≤ mass (t n) d := by
  unfold total mass
  rw [← (summable_succ hn start d).tsum_prod]
  refine (summable_succ hn start d).tsum_le_tsum ?_ (raw_summable (t_pos hn) d)
  intro p
  rw [term_eq]
  split
  · exact raw_nonneg _ _ _
  · exact le_rfl

private def A : ℝ := Real.pi ^ 2 / 6

private theorem mean_approx {u : ℝ} (hu : 0 < u) :
    A / u^2 - 4/u ≤ mass u 0 ∧ mass u 0 ≤ A / u^2 := by
  rw [mass_zero hu]
  obtain ⟨h,h'⟩ := mean_bounds hu
  unfold A
  constructor <;> linarith

private theorem coarse {u : ℝ} (hu : 0 < u) (d : ℕ) :
    mass u (d+1) ≤ mass (u/2) d / (u/2) := by
  rw [le_div_iff₀ (half_pos hu), mul_comm]
  have h := (mass_backward (h := u/2) hu (by linarith) d).trans
    (sub_le_self _ (mass_nonneg _ _))
  rwa [sub_half] at h

private theorem cubic_bound {u : ℝ} (hu : 0 < u) : mass u 2 ≤ 128 * A / u^4 := by
  have h2 := half_pos hu
  have h4 := half_pos h2
  refine (coarse hu 1).trans ?_
  refine (div_le_div_of_nonneg_right (coarse h2 0) h2.le).trans ?_
  refine (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mean_approx h4).2 h4.le) h2.le).trans ?_
  exact le_of_eq (by field_simp; ring)

private theorem eps_zero : Tendsto eps atTop (𝓝 0) := by
  simpa only [eps, Real.sqrt_zero] using RankTransfer.mesh_zero.sqrt

/-- The cubic remainder vanishes even without a restriction on the size of the prefix. -/
theorem cubic_limit (start : ℕ → ℕ) :
    Tendsto (fun n => scale n ^ 3 * total n (start n) 3) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => 128 * A * eps n) atTop (𝓝 0) := by
    simpa only [mul_zero] using eps_zero.const_mul (128*A)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · exact Eventually.of_forall fun n =>
      mul_nonneg (by unfold scale eps; positivity) (total_nonneg _ _ _)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have ht := t_pos hn
    have he : 0 < eps n := Real.sqrt_pos.mpr ht
    have e : eps n ^ 2 = t n := Real.sq_sqrt ht.le
    refine (mul_le_mul_of_nonneg_left ((total_bound hn (start n) 2).trans
      (cubic_bound ht)) (by unfold scale; positivity : 0 ≤ scale n ^ 3)).trans ?_
    rw [scale, ← e]
    exact le_of_eq (by field_simp; ring)

private def lower (s : ℝ) := A * (2+s) / (1+s)^2 - 4*s
private def upper (s : ℝ) := A * (2-s) / (1-s)^2 + 4*s

private theorem lower_bound {s : ℝ} (hs : 0 < s) :
    lower s ≤ (s^2)^3 * mass (s^2) 1 := by
  have ht : 0 < s^2 := by positivity
  have hh : 0 < s^2 * s := by positivity
  have hp := mean_approx (add_pos ht hh)
  have hx := (sub_le_sub (mean_approx ht).1 hp.2).trans (mass_forward ht hh 0)
  have hd : 0 < 1+s := by positivity
  calc
    _ = (s^2)^3 * ((A / (s^2)^2 - 4 / s^2 - A / (s^2 + s^2*s)^2) / (s^2*s)) := by
      unfold lower
      rw [show s^2 + s^2*s = s^2 * (1+s) by ring]
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ hh,mul_comm _ (s^2*s)]
      exact hx

private theorem upper_bound {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (s^2)^3 * mass (s^2) 1 ≤ upper s := by
  have ht : 0 < s^2 := by positivity
  have hh : 0 < s^2 * s := by positivity
  have hd := sub_pos.mpr hs'
  have hm : 0 < s^2 - s^2*s := sub_pos.mpr (mul_lt_of_lt_one_right ht hs')
  have hx := (mass_backward ht hm 0).trans
    (sub_le_sub (mean_approx hm).2 (mean_approx ht).1)
  calc
    _ ≤ (s^2)^3 * ((A / (s^2 - s^2*s)^2 - (A / (s^2)^2 - 4 / s^2)) / (s^2*s)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ hh,mul_comm]
      exact hx
    _ = _ := by
      unfold upper
      rw [show s^2 - s^2*s = s^2 * (1-s) by ring]
      field_simp
      ring

private theorem scale_sq {n : ℕ} (hn : 0<n) : scale n ^ 2 = (t n)^3 := by
  rw [scale,← pow_mul, Nat.mul_comm, pow_mul, eps,Real.sq_sqrt (t_pos hn).le]

/-- The variance limit before removing rows. -/
theorem variance_full :
    Tendsto (fun n => scale n ^ 2 * total n 0 2) atTop (𝓝 V) := by
  have hl : ContinuousAt lower 0 := by
    unfold lower
    fun_prop (disch := norm_num)
  have hu : ContinuousAt upper 0 := by
    unfold upper
    fun_prop (disch := norm_num)
  have hl' := hl.tendsto.comp eps_zero
  have hu' := hu.tendsto.comp eps_zero
  rw [show lower 0 = V by unfold lower A V; norm_num; ring] at hl'
  rw [show upper 0 = V by unfold upper A V; norm_num; ring] at hu'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' hu' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := lower_bound (Real.sqrt_pos.mpr (t_pos hn))
    rw [Real.sq_sqrt (t_pos hn).le] at h
    rw [scale_sq hn,total_uncut hn 1]
    exact h
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hp : 0 < n := by omega
    have he : eps n < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using t_lt_one hn)
    have h := upper_bound (Real.sqrt_pos.mpr (t_pos hp)) he
    rw [Real.sq_sqrt (t_pos hp).le] at h
    rw [scale_sq hp,total_uncut hp 1]
    exact h

private theorem power_sum {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => ((k:ℝ)+1) * Real.exp (-x * ((k:ℝ)+1)))
      (Real.exp x / (Real.exp x-1)^2) := by
  have he := Real.exp_pos x
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hq : ‖Real.exp (-x)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one hq
  have hs' : HasSum (fun k : ℕ => ((k+1:ℕ):ℝ) * Real.exp (-x)^(k+1))
      (Real.exp (-x) / (1-Real.exp (-x))^2) := by
    apply (hasSum_nat_add_iff (f := fun k : ℕ => (k:ℝ) * Real.exp (-x)^k) 1).mpr
    simpa using hs
  convert hs' using 1
  · funext k
    rw [← Real.exp_nat_mul, Nat.cast_add,Nat.cast_one,mul_comm (-x)]
  · rw [Real.exp_neg]
    field_simp
    ring

theorem variance_row_le {n : ℕ} (hn : 0<n) (j : ℕ) :
    (∑' k, term n 0 2 j k) ≤ 1 / (t n)^2 := by
  let x := t n * ((j:ℝ)+1)
  have ht := t_pos hn
  have hx : 0 < x := by unfold x; positivity
  have hrow : (∑' k, term n 0 2 j k) =
      ((j:ℝ)+1)^2 * (Real.exp x / (Real.exp x-1)^2) := by
    rw [← (power_sum hx).tsum_eq,← tsum_mul_left]
    apply tsum_congr
    intro k
    simp only [term,x,Nat.not_lt_zero,if_false,show 2-1=1 by decide,pow_one,neg_mul,mul_assoc]
  rw [hrow]
  refine (mul_le_mul_of_nonneg_left (Localization.exp_over_sq hx) (sq_nonneg _)).trans ?_
  unfold x
  exact le_of_eq (by field_simp; ring)

/-- Removing a prefix decreases the variance by at most one t⁻² per row. -/
theorem variance_loss {n : ℕ} (hn : 0<n) (start : ℕ) :
    total n 0 2 - total n start 2 ≤ (start:ℝ) / (t n)^2 := by
  let g := fun j => (∑' k, term n 0 2 j k) - (∑' k, term n start 2 j k)
  have hvanish : ∀ j ∉ Finset.range start, g j = 0 := by
    intro j hj
    have hp : ¬j < start := fun h => hj (Finset.mem_range.mpr h)
    simp only [g,term,Nat.not_lt_zero,hp,if_false,sub_self]
  have hsum : total n 0 2 - total n start 2 = ∑ j ∈ Finset.range start, g j := by
    rw [← tsum_eq_sum hvanish]
    exact ((summable_succ hn 0 1).prod.tsum_sub (summable_succ hn start 1).prod).symm
  rw [hsum]
  refine (Finset.sum_le_card_nsmul _ _ (1 / (t n)^2) ?_).trans ?_
  · intro j _
    exact (sub_le_self _ (tsum_nonneg (term_nonneg n start 2 j))).trans (variance_row_le hn j)
  · rw [Finset.card_range,nsmul_eq_mul,mul_one_div]

/-- The full and truncated variances have the same leading term. The choice
between the two starts can vary with n. -/
theorem variance_limit {start : ℕ → ℕ}
    (hs : ∀ n, start n = 0 ∨ start n = RankTransfer.J n) :
    Tendsto (fun n => scale n ^ 2 * total n (start n) 2) atTop (𝓝 V) := by
  have ht := variance_full.sub PrefixVariance.normalized_cutoff
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht variance_full ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := mul_le_mul_of_nonneg_left (variance_loss hn (start n)) (sq_nonneg (scale n))
    have hpos := t_pos hn
    have he : scale n ^ 2 * ((start n:ℝ) / (t n)^2) = t n * start n := by
      rw [scale_sq hn]
      field_simp
      ring
    rw [he, mul_sub] at h
    have hle : start n ≤ RankTransfer.J n :=
      (hs n).elim (fun e => e ▸ Nat.zero_le _) (fun e => e.le)
    have hh := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hpos.le
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [total_uncut hn 1]
    exact total_bound hn (start n) 1

end Window.Series
