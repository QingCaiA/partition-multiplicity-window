import Window.GeometricMean
import Window.SeriesData
import Window.FourierData
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# A cubic remainder for a single geometric row

Use separate logarithms of the numerator and denominator of the geometric
characteristic function. Both power series converge inside the open unit
disk, so no choice of a logarithm for the infinite product is needed.
-/

open Filter Complex
open scoped Topology BigOperators
noncomputable section
namespace Window.Central

/-- A global cubic Taylor estimate on the imaginary axis. -/
theorem imaginary_cubic (v : ℝ) :
    ‖Complex.exp ((v : ℂ) * I) - 1 - v * I + (v : ℂ)^2 / 2‖ ≤ 4 * |v| ^ 3 := by
  let z := (v : ℂ) * I
  have hz : ‖z‖ = |v| := by simp [z, norm_mul, Real.norm_eq_abs]
  have he : z ^ 2 = -(v : ℂ)^2 := by rw [show z = (v : ℂ)*I by rfl, mul_pow, I_sq]; ring
  have hid : Complex.exp ((v : ℂ) * I) - 1 - v * I + (v : ℂ)^2 / 2 =
      Complex.exp z - (1 + z + z^2/2) := by rw [he]; unfold z; ring
  rw [hid]
  rcases le_total |v| 1 with hv | hv
  · have h := Complex.exp_bound (show ‖z‖ ≤ 1 by rwa [hz]) (show 0 < 3 by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial, hz] at h
    linarith [show 0 ≤ |v| ^ 3 by positivity]
  · have hez : ‖Complex.exp z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have h1 := norm_sub_le (Complex.exp z) (1 + z + z^2/2)
    have h2 := norm_add_le (1 + z) (z^2 / 2)
    have h3 := norm_add_le (1 : ℂ) z
    rw [hez] at h1
    rw [norm_div, norm_pow, hz, norm_ofNat] at h2
    rw [norm_one, hz] at h3
    nlinarith [show |v|^2 ≤ |v|^3 by
      exact pow_le_pow_right₀ hv (by decide : 2 ≤ 3)]

private theorem log_series {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => z^(k+1) / ((k:ℂ)+1)) (-Complex.log (1-z)) := by
  have h : HasSum (fun k : ℕ => z ^ (k+1) / ((k+1 : ℕ) : ℂ))
      (-Complex.log (1-z)) := by
    apply (hasSum_nat_add_iff (f := fun k : ℕ => z^k / (k : ℂ)) 1).mpr
    simpa using Complex.hasSum_taylorSeries_neg_log hz
  simpa only [Nat.cast_succ] using h

def rowLog (q z : ℝ) :=
  -Complex.log (1 - (q:ℂ) * Complex.exp ((z:ℂ)*I)) - -Complex.log (1 - (q:ℂ))

theorem exp_rowLog {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (z : ℝ) :
    Complex.exp (rowLog q z) =
      ((1-q : ℝ) : ℂ) / (1 - (q:ℂ) * Complex.exp ((z:ℂ)*I)) := by
  have hn : 1 - (q:ℂ) * Complex.exp ((z:ℂ)*I) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hi := congrArg norm he
    rw [norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hq] at hi
    exact hq'.ne hi.symm
  have h1 : 1 - (q:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hq').ne'
  rw [rowLog, neg_sub_neg, Complex.exp_sub, Complex.exp_log h1, Complex.exp_log hn,
    Complex.ofReal_sub, Complex.ofReal_one]

private def coeff (w a b θ : ℝ) : ℂ :=
  ((w/b:ℝ):ℂ) * (Complex.exp (((θ*a*b:ℝ):ℂ) * I) - 1)

private theorem coeff_bound (w a b θ : ℝ) (hw : 0 ≤ w) (ha : 0 < a) (hb : 0 < b) :
    ‖coeff w a b θ - ((θ:ℂ) * I) * ((a * w : ℝ) : ℂ) +
      ((θ:ℂ)^2 / 2) * ((a^2 * b * w : ℝ) : ℂ)‖ ≤
      (4 * |θ|^3) * (a^3 * b^2 * w) := by
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  let z : ℂ := ((θ*a*b : ℝ) : ℂ)
  have he :
      coeff w a b θ - ((θ:ℂ) * I) * ((a * w : ℝ) : ℂ) +
        ((θ:ℂ)^2 / 2) * ((a^2 * b * w : ℝ) : ℂ) =
      ((w/b:ℝ):ℂ) * (Complex.exp (z*I) - 1 - z*I + z^2/2) := by
    unfold coeff z
    push_cast
    field_simp
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hw hb.le)]
  refine (mul_le_mul_of_nonneg_left (imaginary_cubic (θ*a*b)) (div_nonneg hw hb.le)).trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  field_simp
  ring

private theorem coeff_sum (q a θ : ℝ) (hq : 0 < q) (hq' : q < 1) :
    HasSum (fun k : ℕ => coeff (q^(k+1)) a ((k:ℝ)+1) θ) (rowLog q (θ*a)) := by
  have hn : ‖(q:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq.le]
    exact hq'
  have hn' : ‖(q:ℂ) * Complex.exp (((θ*a : ℝ) : ℂ)*I)‖ < 1 := by
    rwa [norm_mul, norm_exp_ofReal_mul_I, mul_one]
  refine ((log_series hn').sub (log_series hn)).congr_fun fun k => ?_
  dsimp only [coeff]
  rw [mul_pow, ← Complex.exp_nat_mul]
  push_cast
  rw [show (θ:ℂ) * a * ((k:ℂ)+1) * I = ((k:ℂ)+1) * (θ * (a:ℂ) * I) by ring]
  ring

open Window.Extremes

private theorem power_weight (t : ℝ) (j k : ℕ) :
    q t j ^ (k+1) = Real.exp (-t * ((j:ℝ)+1) * ((k:ℝ)+1)) := by
  unfold q
  rw [← Real.exp_nat_mul, Nat.cast_succ]
  congr 1
  ring

private theorem linear_sum (t : ℝ) (ht : 0 < t) (j : ℕ) :
    HasSum (fun k : ℕ => ((j:ℝ)+1) * q t j ^ (k+1)) (GeometricMean.summand t j) := by
  have he : ∀ k : ℕ, q t j ^ (k+1) = q (t*((j:ℝ)+1)) k := by
    intro k
    rw [power_weight, q]
    congr 1
    ring
  simp_rw [he]
  unfold GeometricMean.summand
  simpa only [mul_one_div] using
    (Localization.hasSum_q (show 0 < t*((j:ℝ)+1) by positivity)).mul_left ((j:ℝ)+1)

def rowError (n start : ℕ) (θ : ℝ) (j : ℕ) : ℂ :=
  if j < start then 0 else
  rowLog (q (Model.t n) j) (θ * ((j:ℝ)+1)) -
      (θ:ℂ) * I * (GeometricMean.summand (Model.t n) j : ℂ) +
      (θ:ℂ)^2 / 2 * ((∑' k, Series.term n start 2 j k : ℝ) : ℂ)

/-- The centered row error is bounded without restricting the size of θ. -/
theorem rowError_le {n : ℕ} (hn : 0 < n) (start : ℕ) (θ : ℝ) (j : ℕ)
    (h2 : Summable (Series.term n start 2 j)) (h3 : Summable (Series.term n start 3 j)) :
    ‖rowError n start θ j‖ ≤ (4 * |θ|^3) * (∑' k, Series.term n start 3 j k) := by
  unfold rowError
  split
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (tsum_nonneg (Series.term_nonneg _ _ _ _))
  rename_i hjs
  have ht := Model.t_pos hn
  have h0 := coeff_sum (q (Model.t n) j) ((j:ℝ)+1) θ
    (q_pos _ _) (q_lt_one ht _)
  have h1 := (Complex.hasSum_ofReal.mpr (linear_sum (Model.t n) ht j)).mul_left ((θ:ℂ)*I)
  have h2' := (Complex.hasSum_ofReal.mpr h2.hasSum).mul_left ((θ:ℂ)^2/2)
  refine ((h0.sub h1).add h2').norm_le_of_bounded (h3.hasSum.mul_left (4*|θ|^3)) ?_
  intro k
  have he2 : Series.term n start 2 j k =
      ((j:ℝ)+1)^2 * ((k:ℝ)+1) * (q (Model.t n) j)^(k+1) := by
    simp only [Series.term, if_neg hjs, power_weight]
    norm_num
  have he3 : Series.term n start 3 j k =
      ((j:ℝ)+1)^3 * ((k:ℝ)+1)^2 * (q (Model.t n) j)^(k+1) := by
    simp only [Series.term, if_neg hjs, power_weight]
  rw [he2, he3]
  exact coeff_bound _ _ _ _ (pow_nonneg (q_pos _ _).le _) (by positivity) (by positivity)

theorem rowLog_factor (t : ℝ) (ht : 0 < t) (θ : ℝ) (j : ℕ) :
    Complex.exp (rowLog (q t j) (θ * ((j:ℝ)+1))) = Fourier.factor t θ j :=
  exp_rowLog (q_pos _ _).le (q_lt_one ht _) _

end Window.Central
