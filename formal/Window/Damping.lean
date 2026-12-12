import Window.FourierProduct
import Window.PrefixVariance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Uniform damping on the full Fourier circle. We use one short band for small
frequencies and sixteen adjacent bands for the rest of the circle. The
cosine sums telescope, so no intermediate compactness estimate is needed.
-/
noncomputable section
open Filter Real
open scoped Topology
namespace Window.Damping

/-- Each geometric row pays a factor proportional to one minus this cosine. -/
def loss (θ : ℝ) (j : ℕ) := 1 - cos (θ * ((j:ℝ)+1))

theorem loss_nonneg (θ : ℝ) (j : ℕ) : 0 ≤ loss θ j := sub_nonneg.mpr (cos_le_one _)

theorem loss_abs (θ : ℝ) (j : ℕ) : loss |θ| j = loss θ j := by
  unfold loss
  have h : 0 ≤ (j : ℝ)+1 := by positivity
  rw [show |θ| * ((j:ℝ)+1) = |θ * ((j:ℝ)+1)| by rw [abs_mul, abs_of_nonneg h], cos_abs]

private theorem half_sine {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ π) :
    x / 4 ≤ sin (x/2) := by
  refine le_trans ?_ (Real.mul_le_sin (show (0:ℝ) ≤ x/2 by linarith) (by linarith))
  have hpi : (1:ℝ)/2 ≤ 2 / π := by
    rw [le_div_iff₀ pi_pos]
    linarith [pi_le_four]
  exact le_trans (by linarith : x/4 ≤ (1:ℝ)/2 * (x/2))
    (mul_le_mul_of_nonneg_right hpi (show (0:ℝ) ≤ x/2 by linarith))

private theorem short_row {x t : ℝ} {N j : ℕ}
    (ht : 0 < t) (hx : 0 ≤ x) (hxt : x ≤ t)
    (hu : (N:ℝ) ≤ 1/t) (hl : 1/t < (N:ℝ)+1) (hj : j ∈ Finset.Ico N (2*N)) :
    x^2 / (8*t^2) ≤ loss x j := by
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
  have h₁ : (N : ℝ) ≤ j := Nat.cast_le.mpr hj₁
  have h₂ : (j : ℝ)+1 ≤ 2*N := by exact_mod_cast (Nat.succ_le_of_lt hj₂)
  let u := x * ((j:ℝ)+1)
  have hu0 : 0 ≤ u := by unfold u; positivity
  have huπ : u ≤ π := by
    have hnt := (le_div_iff₀ ht).mp hu
    have hprod := mul_le_mul hxt h₂ (by positivity) ht.le
    unfold u
    nlinarith [two_le_pi]
  have hlow : x / t ≤ u := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) hx
  have hs : x/t/4 ≤ sin (u/2) := (div_le_div_of_nonneg_right hlow
    (show (0:ℝ) ≤ 4 by norm_num)).trans (half_sine hu0 huπ)
  have he : loss x j = 2 * sin (u/2)^2 := by
    change 1 - cos u = _
    have hc := Real.cos_two_mul' (u/2)
    rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at hc
    linarith [sin_sq_add_cos_sq (u/2)]
  rw [he, show x^2 / (8*t^2) = 2 * (x/t/4)^2 by field_simp; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (by norm_num)

/-- Telescoping over all rows rather than bounding each cosine separately. -/
private theorem cosine_sum {x : ℝ} (hx : 0 < x) (hb : x ≤ π) {a b : ℕ} (hab : a ≤ b) :
    (∑ j ∈ Finset.Ico a b, cos (x*((j:ℝ)+1))) ≤ 4/x := by
  let s := fun j : ℕ => sin (x*((j:ℝ)+1/2))
  have step (j : ℕ) :
      2 * sin (x/2) * cos (x*((j:ℝ)+1)) = s (j+1) - s j := by
    unfold s
    push_cast
    rw [show x * ((j:ℝ) + 1 + 1 / 2) = x * ((j:ℝ)+1) + x/2 by ring,
        show x * ((j:ℝ) + 1 / 2) = x * ((j:ℝ)+1) - x/2 by ring,
        Real.sin_add, Real.sin_sub]
    ring
  have he : 2 * sin (x/2) * (∑ j ∈ Finset.Ico a b, cos (x*((j:ℝ)+1))) =
      s b - s a := by
    rw [Finset.mul_sum]
    simp_rw [step]
    exact Finset.sum_Ico_sub s hab
  have hlow := half_sine hx.le hb
  have hp : 0 < 2 * sin (x/2) := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [he, ← mul_div_assoc, le_div_iff₀ hx]
  have hsa : -1 ≤ s a := Real.neg_one_le_sin _
  have hsb : s b ≤ 1 := Real.sin_le_one _
  nlinarith

/-- Elementary full-circle bound, valid before any limit in the number of rows. -/
theorem band_bound {t θ : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (hθ : |θ| ≤ π) :
    let N := ⌊1 / t⌋₊
    min (θ^2 / t^3) (1/t) / 16 ≤ ∑ j ∈ Finset.Ico N (17*N), loss θ j := by
  let N := ⌊1 / t⌋₊
  have hu : (N:ℝ) ≤ 1/t := Nat.floor_le (by positivity)
  have hl : 1/t < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hlow : 1/t/2 ≤ (N:ℝ) := by
    have h2 : 2 ≤ 1/t := (le_div_iff₀ ht).mpr (by linarith)
    linarith
  have ha : N ≤ 17*N := by omega
  have he : (∑ j ∈ Finset.Ico N (17*N), loss |θ| j) =
      ∑ j ∈ Finset.Ico N (17*N), loss θ j :=
    Finset.sum_congr rfl fun _ _ => loss_abs _ _
  change _ ≤ ∑ j ∈ Finset.Ico N (17*N), loss θ j
  rw [← he]
  rcases le_or_gt |θ| t with hs|hs
  · calc
      _ ≤ θ^2 / t^3 / 16 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      _ = (1/t/2) * (|θ|^2 / (8*t^2)) := by rw [sq_abs]; ring
      _ ≤ (N:ℝ) * (|θ|^2 / (8*t^2)) := mul_le_mul_of_nonneg_right hlow (by positivity)
      _ = ∑ _j ∈ Finset.Ico N (2*N), |θ|^2 / (8*t^2) := by
        rw [Finset.sum_const, Nat.card_Ico, show 2*N-N=N by omega, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Ico N (2*N), loss |θ| j :=
        Finset.sum_le_sum fun _ hj => short_row ht (abs_nonneg _) hs hu hl hj
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico le_rfl (by omega)) (fun _ _ _ => loss_nonneg _ _)
  · have hc := cosine_sum (ht.trans hs) hθ ha
    have hc' := hc.trans (div_le_div_of_nonneg_left (by norm_num) ht hs.le)
    unfold loss
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      mul_one, Nat.cast_sub ha, Nat.cast_mul, Nat.cast_ofNat]
    rw [div_eq_mul_one_div (4:ℝ) t] at hc'
    linarith [min_le_right (θ^2/t^3) (1/t), one_div_pos.mpr ht]

open Window.Fourier Window.Extremes

/-- Exact denominator of a geometric factor. -/
private theorem denominator (r u : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((u:ℂ) * Complex.I)‖ ^ 2 =
      (1-r)^2 + 2*r*(1-cos u) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (Complex.exp _),
    Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [Complex.normSq_one, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  ring

/-- Pointwise contraction, valid no matter how close q is to one. -/
theorem norm_factor_le {t : ℝ} (ht : 0 < t) (θ : ℝ) (j : ℕ) :
    ‖factor t θ j‖ ≤ exp (-(q t j * loss θ j)/4) := by
  let r := q t j
  let u := θ * ((j:ℝ)+1)
  let d := (1-r)^2 + 2*r*loss θ j
  have hr : 0 < r := q_pos t j
  have hr1 : r < 1 := q_lt_one ht j
  have hd : 0 < d := add_pos_of_pos_of_nonneg (pow_pos (sub_pos.mpr hr1) 2)
    (mul_nonneg (by positivity) (loss_nonneg θ j))
  have hle : d ≤ 4 := by
    have h2 : loss θ j ≤ 2 := by unfold loss; linarith [Real.neg_one_le_cos u]
    have he := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*r by positivity)
    unfold d
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1+r) (show 1+r ≤ 2 by linarith) 2]
  have hsq : ‖factor t θ j‖ ^ 2 = (1-r)^2 / d := by
    unfold factor
    rw [norm_div, div_pow, denominator, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_ofReal, ← pow_two]
    rfl
  have hrle : 0 ≤ r * loss θ j := mul_nonneg hr.le (loss_nonneg _ _)
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [hsq, sq (exp _), ← Real.exp_add]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [div_le_iff₀ hd]
  have hm := mul_le_mul_of_nonneg_left hle hrle
  change (1-r)^2 ≤ (-(r * loss θ j)/4 + -(r * loss θ j)/4 + 1) * d
  have he : (1-r)^2 = d - 2*(r * loss θ j) := by unfold d; ring
  rw [he]
  calc
    _ = (-(r * loss θ j)/4 + -(r * loss θ j)/4 + 1) * d +
      (r * loss θ j * d - r * loss θ j * 4)/2 := by ring
    _ ≤ _ := add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hm) (by norm_num))

/-- One constant for the full and truncated products. -/
def c : ℝ := exp (-17) / 64

theorem c_pos : 0 < c := by unfold c; positivity

theorem product_bound {t θ : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (hθ : |θ| ≤ π)
    {start k : ℕ} (hs : start ≤ ⌊1/t⌋₊) (hk : 17 * ⌊1/t⌋₊ ≤ k) :
    ‖∏ j ∈ Finset.Ico start k, factor t θ j‖ ≤ exp (-c * min (θ^2 / t^3) (1/t)) := by
  let N := ⌊1/t⌋₊
  have hq : ∀ j ∈ Finset.Ico N (17*N), exp (-17) ≤ q t j := by
    intro j hj
    have hj' : (j:ℝ)+1 ≤ 17*N := by exact_mod_cast (Finset.mem_Ico.mp hj).2
    have hnt : (N:ℝ) * t ≤ 1 := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right hj' ht.le]
  have hsum : exp (-17) * (min (θ^2 / t^3) (1/t) / 16) ≤
      ∑ j ∈ Finset.Ico start k, q t j * loss θ j := by
    refine (mul_le_mul_of_nonneg_left (band_bound ht ht' hθ) (Real.exp_pos _).le).trans ?_
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico hs hk) (fun j _ _ => mul_nonneg (q_pos t j).le (loss_nonneg θ j)))
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hq j hj) (loss_nonneg θ j)
  rw [norm_prod]
  calc
    _ ≤ ∏ j ∈ Finset.Ico start k, exp (-(q t j * loss θ j)/4) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => norm_factor_le ht θ j)
    _ ≤ _ := by
      rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.sum_div, Finset.sum_neg_distrib, c]
      linarith only [hsum]

/-- Once the geometric products have been identified with the characteristic
    function, the damping is uniform on the entire frequency interval. -/
theorem whole_circle :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ start : ℕ,
      start = 0 ∨ start = RankTransfer.J n → ∀ θ : ℝ, |θ| ≤ Real.pi →
      ‖cf n start θ‖ ≤ exp (-c * min (θ^2 / Model.t n ^ 3) (1 / Model.t n)) := by
  refine ⟨c,c_pos,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    RankTransfer.mesh_zero.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    PrefixVariance.normalized_cutoff.eventually_lt_const (by norm_num : (0:ℝ) < 1)]
      with n hn ht hc
  intro start hstart θ hθ
  have hp := Model.t_pos hn
  have hs : start ≤ ⌊1 / Model.t n⌋₊ := by
    rcases hstart with rfl|rfl
    · exact Nat.zero_le _
    · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hp, mul_comm]
      exact hc.le
  apply le_of_tendsto (product_limit hn start θ).norm
  filter_upwards [eventually_ge_atTop (17 * ⌊1 / Model.t n⌋₊)] with k hk
  exact product_bound hp ht.le hθ hs hk

end Window.Damping
