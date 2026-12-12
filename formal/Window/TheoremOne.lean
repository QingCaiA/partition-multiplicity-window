import Window.ErrorField
import Window.Approx
import Window.FiniteLaws
import Window.IntegralVersion
import Window.SchauderBrownian
import Window.Covariance

/-! Equation (4), finite-dimensional convergence for uniform partitions,
and the full analytic and smooth process limits of Theorem 1. -/
noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology Window.Derivatives
namespace Window
open Model Estimates ErrorField

theorem disk_approximation : DiskApproximation := by
  intro S m ν hν e he R hR
  refine ⟨(R+1)^2 * Approx.bound (R+1), ?_, ?_⟩
  · exact mul_pos (by positivity) (Approx.bound_pos _)
  filter_upwards [eventually_ge_atTop (2:ℕ),
    Kernel.tendsto_H.eventually (eventually_ge_atTop (1:ℝ))] with n hn hh
  have hn' : 0 < n := by omega
  have hb (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (R+1)) :
      Integrable (fun w => ‖(fn n (coeff ν e n w)).val z‖^2) ν ∧
      (∫ w, ‖(fn n (coeff ν e n w)).val z‖^2 ∂ν) ≤ Approx.bound (R+1) / H n := by
    simp_rw [field_eval he hn']
    exact Approx.pointwise he hn hh (mem_closedBall_zero_iff.mp hz)
  obtain ⟨hi,hu⟩ := Disk.disk_second_moment hR (field_meas he hn') hb
  have hsup (w : S) := sup_eq he hn' hR w
  refine ⟨fun z => (Occupancy.distinctSum_L2 he hn' z).integrable one_le_two,
    Eventually.of_forall fun w => (hsup w).1, ?_, ?_⟩
  · simp_rw [fun w => (hsup w).2]
    exact hi
  · simp_rw [fun w => (hsup w).2]
    rw [mul_div_assoc]
    exact hu

theorem real_approximation : Samples.approximation :=
  fun x => ⟨Approx.error_integrable UnitModel.unit_rows x, Approx.error_limit UnitModel.unit_rows x⟩

def limitProcess (ω : Schauder.Sample) := PathIntegral.version (Schauder.path ω)

theorem integral_model : Targets.IntegralVersion Schauder.law Schauder.path limitProcess :=
  PathIntegral.integral_version Schauder.brownian

theorem sample_convergence : Upgrade.RealSamples Schauder.law limitProcess :=
  Samples.sample_laws integral_model real_approximation

theorem analytic_weak :
    Targets.Weak (fun _ q => Model.analyticX q) Schauder.law limitProcess :=
  Upgrade.partition_weak integral_model sample_convergence Observable.partition_second

theorem entire_limit : Targets.EntireLimit :=
  ⟨Schauder.Sample, inferInstance, Schauder.law, inferInstance, Schauder.path, limitProcess,
    integral_model, analytic_weak⟩

theorem smooth_limit : Targets.SmoothLimit :=
  Targets.smooth_of_entire entire_limit

theorem theorem_one :
    Targets.EntireLimit ∧ Targets.SmoothLimit ∧ Targets.DerivativeCovariance :=
  ⟨entire_limit, smooth_limit, derivative_covariance⟩

end Window
