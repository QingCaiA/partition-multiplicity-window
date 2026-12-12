import Window.ModesRow

/-!
# Characteristic function convergence for the independent analytic field

A continuous real profile gives a one-dimensional weighted sum. Its variance
converges by the logarithmic Riemann sum while the sum of cubed absolute
coefficients tends to zero. The product estimate applies to every projection,
including degenerate projections and arbitrary complex evaluation points.
-/

open Filter MeasureTheory ProbabilityTheory Complex Set
open scoped Topology
noncomputable section
namespace Window.Modes
open Window.Model Window.UnitModel Window.Fourier

def K (n : ℕ) := ⌊1 / eps n⌋₊

def node (n j : ℕ) := 1 - Real.log ((j:ℝ)+1) / H n

def coeff (n : ℕ) (g : ℝ → ℝ) (j : ℕ) :=
  1 / Real.sqrt (H n) * (g (node n j) / Real.sqrt ((j:ℝ)+1))

/-- Variance sum for a continuous test profile on the parameter interval. -/
theorem square_limit {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (1/2:ℝ) 1)) :
    Tendsto (fun n => ∑ j ∈ Finset.range (K n), (coeff n g j)^2)
      atTop (𝓝 (∫ v in (1/2:ℝ)..1, (g v)^2)) := by
  refine (Kernel.partition_logSum (hg.pow 2)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  change (∑ j ∈ Finset.Icc 1 (K n), ((j:ℝ)⁻¹ / H n) •
    (g (1 - Real.log j / H n))^2) = _
  rw [← Nat.Ico_succ_right, Finset.sum_Ico_eq_sum_range, Nat.succ_sub_one]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.add_comm 1 j, Nat.cast_succ, smul_eq_mul, coeff, mul_pow, div_pow, div_pow,
    Real.sq_sqrt (H_pos hn).le, Real.sq_sqrt (by positivity)]
  unfold node
  ring

theorem node_in {n j : ℕ} (hn : 2 ≤ n) (hj : j ∈ Finset.range (K n)) :
    node n j ∈ Icc (1/2:ℝ) 1 := by
  have hh := H_pos hn
  have hj' : j + 1 ≤ Harmonic.cutoff (H n) := by
    rw [Kernel.cutoff_H (show 0 < n by omega)]
    exact Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  have hle : ((j:ℝ)+1) ≤ Real.exp (H n / 2) := by
    rw [← Nat.cast_succ]
    exact (Nat.cast_le.mpr hj').trans (Nat.floor_le (Real.exp_pos _).le)
  have hl := (Real.log_le_iff_le_exp (by positivity : (0:ℝ)<j+1)).mpr hle
  have hp : Real.log ((j:ℝ)+1) / H n ≤ 1/2 := (div_le_iff₀ hh).mpr (by linarith)
  exact ⟨by unfold node; linarith, sub_le_self _ (div_nonneg (Real.log_nonneg
    (by linarith [Nat.cast_nonneg (α := ℝ) j])) hh.le)⟩

theorem cube_limit {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (1/2:ℝ) 1)) :
    Tendsto (fun n => ∑ j ∈ Finset.range (K n), |coeff n g j|^3) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (1/2:ℝ)) (b := 1)).exists_bound_of_continuousOn hg
  have hs : Tendsto (fun n => Real.sqrt (H n)) atTop atTop := by
    have hz : Tendsto Real.sqrt atTop atTop := by
      change Tendsto (fun x => Real.sqrt x) atTop atTop
      simp_rw [Real.sqrt_eq_rpow]
      exact tendsto_rpow_atTop (by norm_num)
    exact hz.comp Kernel.tendsto_H
  have ht := (hs.const_div_atTop B).mul (square_limit hg)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => by positivity
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hh := Real.sqrt_pos.mpr (H_pos hn)
  have hg' : |g (node n j)| ≤ B := hB _ (node_in hn hj)
  have hden : 1 ≤ Real.sqrt ((j:ℝ)+1) :=
    Real.le_sqrt_of_sq_le (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hle : |coeff n g j| ≤ B / Real.sqrt (H n) := by
    rw [coeff, abs_mul, abs_of_pos (one_div_pos.mpr hh), abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _), one_div, div_eq_inv_mul B]
    exact mul_le_mul_of_nonneg_left
      ((div_le_self (abs_nonneg _) hden).trans hg') (inv_nonneg.mpr hh.le)
  rw [pow_succ, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

private theorem product_error (s : Finset ℕ) (a : ℕ → ℝ) :
    ‖(∏ j ∈ s, phi (a j)) - ∏ j ∈ s, gaussian (a j)‖ ≤
      C * ∑ j ∈ s, |a j|^3 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    let P := ∏ j ∈ s, phi (a j)
    let G := ∏ j ∈ s, gaussian (a j)
    have hP : ‖P‖ ≤ 1 := by
      unfold P
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => phi_norm _)
    rw [Finset.prod_insert his, Finset.prod_insert his, Finset.sum_insert his, mul_add]
    change ‖phi (a i) * P - gaussian (a i) * G‖ ≤ _
    rw [show phi (a i) * P - gaussian (a i) * G =
      (phi (a i) - gaussian (a i)) * P + gaussian (a i) * (P - G) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hP).trans (phi_gaussian _)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (gaussian_norm _)).trans ih

/-- Sum of independent, centered square-root exponential variables with
coefficients obtained by sampling a real test profile. -/
def projection (n : ℕ) (g : ℝ → ℝ) (ω : ℕ → ℝ) :=
  ∑ j ∈ Finset.range (K n), coeff n g j * noise (E j ω)

theorem projection_product (n : ℕ) (g : ℝ → ℝ) :
    (∫ ω, wave (projection n g ω) ∂μ) =
      ∏ j ∈ Finset.range (K n), phi (coeff n g j) := by
  let f := fun j y => wave (coeff n g j * noise y)
  have hm : ∀ j, Measurable (f j) := fun j =>
    wave_continuous.measurable.comp ((measurable_id.sqrt.sub_const shift).const_mul _)
  have hi : iIndepFun (fun j => f j ∘ E j) μ := independent.comp f hm
  have he : (fun ω => wave (projection n g ω)) =
      fun ω => ∏ j ∈ Finset.range (K n), (f j ∘ E j) ω := by
    funext ω
    simp only [projection, f, wave, Function.comp_apply, Complex.ofReal_sum, Finset.sum_mul,
      Complex.exp_sum]
  rw [he, Fourier.indep_product (fun j => f j ∘ E j) (fun j =>
    (hm j).comp (measurable_pi_apply j)) hi]
  exact Finset.prod_congr rfl fun j _ => phi_eq _ j

theorem gaussian_product (n : ℕ) (g : ℝ → ℝ) :
    (∏ j ∈ Finset.range (K n), gaussian (coeff n g j)) =
    Complex.exp (((-variance * (∑ j ∈ Finset.range (K n), (coeff n g j)^2) / 2 : ℝ) : ℂ)) := by
  simp only [gaussian, Finset.mul_sum, Finset.sum_div, Complex.ofReal_sum, Complex.exp_sum]

/-- A characteristic-function CLT for every continuous real profile.
This also handles degenerate projections with zero limiting variance. -/
theorem profile_limit {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (1/2:ℝ) 1)) :
    Tendsto (fun n => ∫ ω, wave (projection n g ω) ∂μ) atTop
      (𝓝 (Complex.exp (((-variance * (∫ v in (1/2:ℝ)..1, (g v)^2) / 2 : ℝ) : ℂ)))) := by
  have hx := Complex.continuous_exp.continuousAt.tendsto.comp
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (((square_limit hg).const_mul (-variance)).div_const 2))
  have he : Tendsto (fun n =>
      (∏ j ∈ Finset.range (K n), phi (coeff n g j)) -
      ∏ j ∈ Finset.range (K n), gaussian (coeff n g j)) atTop (𝓝 0) := by
    have hz := (cube_limit hg).const_mul C
    rw [mul_zero] at hz
    exact squeeze_zero_norm' (Eventually.of_forall fun _ => product_error _ _) hz
  have h := he.add hx
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, projection_product, gaussian_product, sub_add_cancel]

variable {d : ℕ}

/-- Every real-linear projection of complex evaluations is covered by the
real part of a complex-linear combination. -/
def complexProfile (z c : Fin d → ℂ) (v : ℝ) :=
  (∑ i, c i * Complex.exp (z i * (v : ℂ))).re

theorem complexProjection (n : ℕ) (z c : Fin d → ℂ) (ω : ℕ → ℝ) :
    (∑ i, c i * Estimates.P E n ω (z i)).re = projection n (complexProfile z c) ω := by
  unfold Estimates.P
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let a := (1 / Real.sqrt (H n)) * (1 / Real.sqrt ((j:ℝ)+1)) * noise (E j ω)
  let v := node n j
  have he : ∀ i, c i * (1 / (Real.sqrt (H n) : ℂ) *
      (Complex.exp (z i * (v : ℂ)) / (Real.sqrt ((j:ℝ)+1) : ℂ) *
        (noise (E j ω) : ℂ))) =
      c i * Complex.exp (z i * (v : ℂ)) * (a : ℂ) := by
    intro i
    unfold a
    push_cast
    ring
  change (∑ i, c i * (1 / (Real.sqrt (H n) : ℂ) *
      (Complex.exp (z i * (v : ℂ)) / (Real.sqrt ((j:ℝ)+1) : ℂ) *
        (noise (E j ω) : ℂ)))).re = _
  simp_rw [he]
  rw [← Finset.sum_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  unfold a coeff complexProfile v
  ring

theorem complex_characteristic_limit (z c : Fin d → ℂ) :
    Tendsto (fun n => ∫ ω, wave (∑ i, c i * Estimates.P E n ω (z i)).re ∂μ) atTop
      (𝓝 (Complex.exp (((-variance *
        (∫ v in (1/2:ℝ)..1, (complexProfile z c v)^2) / 2 : ℝ) : ℂ)))) := by
  have hc : Continuous (complexProfile z c) := by unfold complexProfile; fun_prop
  simp_rw [complexProjection]
  exact profile_limit hc.continuousOn

def realProfile (x c : Fin d → ℝ) (v : ℝ) :=
  ∑ i, c i * Real.exp (x i * v)

theorem realProjection (n : ℕ) (x c : Fin d → ℝ) (ω : ℕ → ℝ) :
    (∑ i, c i * (Estimates.P E n ω (x i : ℂ)).re) =
      projection n (realProfile x c) ω := by
  have hcp : complexProfile (fun i => (x i : ℂ)) (fun i => (c i : ℂ)) =
      realProfile x c := by
    funext v
    unfold complexProfile realProfile
    conv_rhs => rw [← Complex.ofReal_re (∑ i, c i * Real.exp (x i * v))]
    push_cast
    rfl
  rw [← hcp, ← complexProjection, Complex.re_sum]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Identify the limiting variance of a projection with its Gaussian
covariance quadratic form, including repeated evaluation points. -/
theorem quadratic_form (x c : Fin d → ℝ) :
    variance * (∫ v in (1/2:ℝ)..1, (realProfile x c v)^2) =
      ∑ i, ∑ j, c i * c j * Kernel.covariance (x i) (x j) := by
  let f := fun i j v => c i * c j * Real.exp ((x i + x j) * v)
  have he : ∀ v, (realProfile x c v)^2 = ∑ i, ∑ j, f i j v := by
    intro v
    unfold realProfile
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold f
    rw [add_mul, Real.exp_add]
    ring
  have hf : ∀ i j, Continuous (f i j) := by intro i j; unfold f; fun_prop
  have hg : ∀ i, Continuous (fun v => ∑ j, f i j v) :=
    fun i => continuous_finset_sum _ (fun j _ => hf i j)
  simp_rw [he]
  rw [intervalIntegral.integral_finset_sum (fun i _ => (hg i).intervalIntegrable _ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finset_sum (fun j _ => (hf i j).intervalIntegrable _ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f variance Kernel.covariance Kernel.moment
  simp only [pow_zero, one_mul, intervalIntegral.integral_const_mul]
  ring

/-- Joint Gaussian characteristic function limit for real evaluations of P,
the independent field in the paper. -/
theorem characteristic_limit (x c : Fin d → ℝ) :
    Tendsto (fun n => ∫ ω, wave (∑ i, c i * (Estimates.P E n ω (x i : ℂ)).re) ∂μ) atTop
      (𝓝 (Complex.exp (((-(∑ i, ∑ j, c i * c j * Kernel.covariance (x i) (x j)) / 2 : ℝ) : ℂ)))) := by
  have hc : Continuous (realProfile x c) := by unfold realProfile; fun_prop
  simp_rw [realProjection]
  rw [← quadratic_form, ← neg_mul]
  exact profile_limit hc.continuousOn

end Window.Modes
