import Window.Model
import Window.Harmonic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The deterministic covariance kernel

We specialize equation (5) to the exact partition scale and to products of
derivatives of the exponential modes in the independent sum. We also differentiate
the proposed integral kernel in both arguments, to every order. These are
deterministic results. Identifying an expectation of a stochastic integral with
this kernel is a separate probabilistic step.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace Window.Kernel

open Window.Model Window.Harmonic

theorem tendsto_H : Tendsto H atTop atTop := by
  have ht : Tendsto (fun n : ℕ => 6 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hs : Tendsto (fun n : ℕ => Real.sqrt (6 * (n : ℝ))) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [ht.eventually (eventually_ge_atTop (b^2))] with n hn
    exact Real.le_sqrt_of_sq_le hn
  apply Real.tendsto_log_atTop.comp
  simpa only [t, one_div, inv_div] using hs.atTop_div_const Real.pi_pos

theorem cutoff_H {n : ℕ} (hn : 0 < n) :
    cutoff (H n) = ⌊1 / eps n⌋₊ := by
  unfold cutoff H eps
  rw [Real.exp_half, Real.exp_log (one_div_pos.mpr (t_pos hn)), one_div, Real.sqrt_inv, one_div]

/-- Equation (5) along the sequence of parameters in Theorem 1. -/
theorem partition_logSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h : ℝ → E} (hc : ContinuousOn h (Icc (1/2 : ℝ) 1)) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.Icc 1 ⌊1 / eps n⌋₊,
      ((j : ℝ)⁻¹ / H n) • h (1 - Real.log j / H n))
      atTop (𝓝 (∫ v in (1/2 : ℝ)..1, h v)) := by
  refine ((tendsto_logSum hc).comp tendsto_H).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply, logSum, cutoff_H hn]

def mode (v x : ℝ) := Real.exp (x * v)

theorem mode_derivative (v : ℝ) (r : ℕ) :
    iteratedDeriv r (mode v) = fun x => v ^ r * Real.exp (x * v) := by
  induction r with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]; rfl
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [(((hasDerivAt_id' x).mul_const v).exp.const_mul (v^r)).deriv, pow_succ]
    ring

def moment (r : ℕ) (x : ℝ) := ∫ v in (1/2 : ℝ)..1, v ^ r * Real.exp (x * v)

theorem moment_hasDerivAt (r : ℕ) (x : ℝ) :
    HasDerivAt (moment r) (moment (r+1) x) x := by
  let f (k : ℕ) (u v : ℝ) := v ^ k * Real.exp (u * v)
  have hc (k : ℕ) (u : ℝ) : Continuous (f k u) := by
    unfold f
    fun_prop
  have hc' : Continuous (fun z : ℝ × ℝ => f (r+1) z.1 z.2) := by
    unfold f
    fun_prop
  have hcpt : IsCompact (Metric.closedBall x 1 ×ˢ Icc (1/2 : ℝ) 1) :=
    (isCompact_closedBall x 1).prod isCompact_Icc
  obtain ⟨B,hB⟩ := hcpt.exists_bound_of_continuousOn hc'.continuousOn
  have hd (u v : ℝ) : HasDerivAt (fun y => f r y v) (f (r+1) u v) u := by
    unfold f
    convert ((hasDerivAt_id' u).mul_const v).exp.const_mul (v^r) using 1
    rw [pow_succ]
    ring
  unfold moment
  simp_rw [intervalIntegral.integral_of_le (show (1/2 : ℝ) ≤ 1 by norm_num)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (1/2 : ℝ) 1)) (F := f r) (F' := f (r+1))
    (x₀ := x) (bound := fun _ => B) (show (0 : ℝ) < 1 by norm_num)
    (Eventually.of_forall fun u => (hc r u).aestronglyMeasurable)
    (hc r x).integrableOn_Ioc (hc (r+1) x).aestronglyMeasurable ?_
    (continuous_const.integrableOn_Ioc) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    intro u hu
    exact hB (u,v) ⟨Metric.ball_subset_closedBall hu, Ioc_subset_Icc_self hv⟩
  · exact Eventually.of_forall fun v u _ => hd u v

/-- The kernel in Theorem 1, at orders zero and zero. -/
def covariance (x y : ℝ) := (1 - Real.pi / 4) * moment 0 (x+y)

/-- The closed form in the source report, including its removable singularity. -/
theorem covariance_formula (x y : ℝ) :
    covariance x y = (1 - Real.pi / 4) * (if x+y = 0 then 1/2
      else (Real.exp (x+y) - Real.exp ((x+y)/2))/(x+y)) := by
  unfold covariance moment
  simp only [pow_zero, one_mul]
  split
  · rename_i h
    rw [h]
    simp only [zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rename_i h
    have hd (v : ℝ) : HasDerivAt (fun u => Real.exp ((x+y)*u)/(x+y))
        (Real.exp ((x+y)*v)) v := by
      simpa only [mul_one, mul_div_cancel_right₀ _ h] using
        (((hasDerivAt_id' v).const_mul (x+y)).exp.div_const (x+y))
    have hc : Continuous (fun u : ℝ => Real.exp ((x+y)*u)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      (hc.intervalIntegrable _ _), mul_one, ← sub_div, mul_one_div]

private theorem right_deriv (s : ℕ) (x : ℝ) :
    iteratedDeriv s (covariance x) =
      fun y => (1 - Real.pi / 4) * moment s (x+y) := by
  induction s with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ s ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    simpa only [Function.comp_def, mul_one] using
      (((moment_hasDerivAt s (x+y)).comp y ((hasDerivAt_id' y).const_add x)).const_mul
        (1 - Real.pi / 4)).deriv

/-- All mixed derivatives agree with the integral formula printed in Theorem 1. -/
theorem mixed_deriv (r s : ℕ) (x y : ℝ) :
    iteratedDeriv r (fun u => iteratedDeriv s (covariance u) y) x =
      (1 - Real.pi / 4) * ∫ v in (1/2 : ℝ)..1, v^(r+s) * Real.exp ((x+y)*v) := by
  change _ = (1 - Real.pi / 4) * moment (r+s) (x+y)
  induction r generalizing x with
  | zero => simp only [iteratedDeriv_zero, right_deriv, zero_add]
  | succ r ih =>
    rw [iteratedDeriv_succ, funext ih, Nat.succ_add]
    simpa only [Function.comp_def, mul_one] using
      (((moment_hasDerivAt (r+s) (x+y)).comp x ((hasDerivAt_id' x).add_const y)).const_mul
        (1 - Real.pi / 4)).deriv

/-- Harmonic covariance sums with *actual* iterated derivatives, at the partition scale. -/
theorem derivative_covariance_limit (r s : ℕ) (x y : ℝ) :
    Tendsto (fun n : ℕ => (1 - Real.pi / 4) * ∑ j ∈ Finset.Icc 1 ⌊1 / eps n⌋₊,
      ((j : ℝ)⁻¹ / H n) *
        (iteratedDeriv r (mode (1 - Real.log j / H n)) x *
         iteratedDeriv s (mode (1 - Real.log j / H n)) y))
      atTop (𝓝 ((1 - Real.pi / 4) *
        ∫ v in (1/2 : ℝ)..1, v^(r+s) * Real.exp ((x+y)*v))) := by
  have hc : Continuous (fun v : ℝ => v^(r+s) * Real.exp ((x+y)*v)) := by fun_prop
  have hmode (v : ℝ) :
      iteratedDeriv r (mode v) x * iteratedDeriv s (mode v) y =
        v^(r+s) * Real.exp ((x+y)*v) := by
    rw [mode_derivative, mode_derivative, pow_add, add_mul, Real.exp_add]
    ring
  simp_rw [hmode]
  exact (partition_logSum hc.continuousOn).const_mul (1 - Real.pi / 4)

end Window.Kernel
