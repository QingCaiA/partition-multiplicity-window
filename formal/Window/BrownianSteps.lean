import Window.Targets
import Window.Kernel

/-!
Second moments of the left-step sums in the definition of the Brownian
integral. Only finite mixed second moments of the continuous paths enter
the calculation. A uniform Riemann-sum estimate gives the limiting kernel.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology Interval
namespace Window.BrownianSteps
open Window.Targets

variable {N i j : ℕ}

def width (N : ℕ) := 1 / (2 * (N : ℝ))

private theorem width_pos (hN : 0 < N) : 0 < width N := by
  unfold width
  positivity

private theorem mesh_first (N : ℕ) : mesh N 0 = 1/2 := by simp [mesh]

private theorem mesh_last (hN : 0 < N) : mesh N N = 1 := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold mesh
  field_simp
  ring

private theorem mesh_width (N i : ℕ) : mesh N (i+1) - mesh N i = width N := by
  unfold mesh width
  push_cast
  ring

private theorem mesh_mono (N : ℕ) : Monotone (mesh N) := by
  intro i j h
  exact add_le_add_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h)
    (by positivity : (0 : ℝ) ≤ 2 * N)) _

private theorem mesh_mem (hN : 0 < N) (hi : i ≤ N) : mesh N i ∈ Icc (0:ℝ) 1 := by
  have h1 := mesh_mono N (Nat.zero_le i)
  have h2 := mesh_mono N hi
  rw [mesh_first] at h1
  rw [mesh_last hN] at h2
  exact ⟨by linarith, h2⟩

private theorem riemann {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun N => ∑ i ∈ Finset.range N, width N * f (mesh N i))
      atTop (𝓝 (∫ x in (1/2 : ℝ)..1, f x)) := by
  have hw : Tendsto width atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)).const_div_atTop 1
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous hf.continuousOn) η hη
  filter_upwards [eventually_gt_atTop (0:ℕ), hw.eventually_lt_const hδ] with N hN hsmall
  have he := intervalIntegral.sum_integral_adjacent_intervals (n := N) (a := mesh N)
    (μ := volume) (fun _ _ => hf.intervalIntegrable _ _)
  rw [mesh_first, mesh_last hN] at he
  rw [dist_eq_norm, ← he, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range N, η * width N := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hle := mesh_mono N (Nat.le_succ i)
      have hl := mesh_mem hN hi'.le
      have hu := mesh_mem hN hi'
      have hcell := intervalIntegral.norm_integral_le_of_norm_le_const (C := η)
        (a := mesh N i) (b := mesh N (i+1)) (f := fun z => f (mesh N i) - f z) (by
          rw [uIoc_of_le hle]
          intro z hz
          rw [← dist_eq_norm]
          apply le_of_lt
          refine hmod _ hl z ⟨hl.1.trans hz.1.le, hz.2.trans hu.2⟩ ?_
          rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1.le)]
          exact (sub_le_sub_right hz.2 _).trans_lt ((mesh_width N i).trans_lt hsmall))
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, mesh_width,
        abs_of_nonneg (width_pos hN).le] at hcell
      exact hcell
    _ = η / 2 := by
      have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, width]
      field_simp
      ring
    _ < η := half_lt_self hη

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → C(ℝ,ℝ)}

private def inc (W : Ω → C(ℝ,ℝ)) (N i : ℕ) (ω : Ω) : ℝ :=
  W ω (mesh N (i+1)) - W ω (mesh N i)

variable (hi : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
    Integrable (fun ω => W ω s * W ω t) μ)
  (hc : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
    (∫ ω, W ω s * W ω t ∂μ) = min s t)

include hi in
private theorem inc_integrable (hN : 0 < N) (ha : i < N) (hb : j < N) :
    Integrable (fun ω => inc W N i ω * inc W N j ω) μ := by
  simp only [inc, sub_mul]
  simp only [mul_sub]
  exact ((hi _ _ (mesh_mem hN ha) (mesh_mem hN hb)).sub
      (hi _ _ (mesh_mem hN ha) (mesh_mem hN hb.le))).sub
    ((hi _ _ (mesh_mem hN ha.le) (mesh_mem hN hb)).sub
      (hi _ _ (mesh_mem hN ha.le) (mesh_mem hN hb.le)))

private theorem min_identity (N i j : ℕ) :
    min (mesh N (i+1)) (mesh N (j+1)) - min (mesh N (i+1)) (mesh N j) -
      (min (mesh N i) (mesh N (j+1)) - min (mesh N i) (mesh N j)) =
        if i = j then width N else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne, min_eq_left (mesh_mono N (Nat.succ_le_succ h.le)),
      min_eq_left (mesh_mono N h), min_eq_left (mesh_mono N (Nat.le_succ_of_le h.le)),
      min_eq_left (mesh_mono N h.le)]
    ring
  · rw [if_pos rfl, min_self, min_eq_right (mesh_mono N (Nat.le_succ i)),
      min_eq_left (mesh_mono N (Nat.le_succ i)), min_self, sub_self, sub_zero, mesh_width]
  · rw [if_neg h.ne', min_eq_right (mesh_mono N (Nat.succ_le_succ h.le)),
      min_eq_right (mesh_mono N (Nat.le_succ_of_le h.le)), min_eq_right (mesh_mono N h),
      min_eq_right (mesh_mono N h.le)]
    ring

include hi hc in
private theorem inc_cov (hN : 0 < N) (ha : i < N) (hb : j < N) :
    (∫ ω, inc W N i ω * inc W N j ω ∂μ) = if i = j then width N else 0 := by
  have haa := mesh_mem hN ha.le
  have hab := mesh_mem hN ha
  have hba := mesh_mem hN hb.le
  have hbb := mesh_mem hN hb
  simp only [inc, sub_mul]
  simp only [mul_sub]
  rw [integral_sub (f := fun ω => W ω (mesh N (i+1)) * W ω (mesh N (j+1)) -
        W ω (mesh N (i+1)) * W ω (mesh N j))
      (g := fun ω => W ω (mesh N i) * W ω (mesh N (j+1)) - W ω (mesh N i) * W ω (mesh N j))
      ((hi _ _ hab hbb).sub (hi _ _ hab hba)) ((hi _ _ haa hbb).sub (hi _ _ haa hba)),
    integral_sub (hi _ _ hab hbb) (hi _ _ hab hba),
    integral_sub (hi _ _ haa hbb) (hi _ _ haa hba),
    hc _ _ hab hbb, hc _ _ hab hba, hc _ _ haa hbb, hc _ _ haa hba]
  exact min_identity N i j

private theorem step_real (N : ℕ) (w : C(ℝ,ℝ)) (x : ℝ) :
    (brownSum N w x).re = Real.sqrt (1-Real.pi/4) *
      ∑ i ∈ Finset.range N, Real.exp (x * mesh N i) *
        (w (mesh N (i+1)) - w (mesh N i)) := by
  have he : brownSum N w x =
      ((Real.sqrt (1-Real.pi/4) *
        ∑ i ∈ Finset.range N, Real.exp (x * mesh N i) *
          (w (mesh N (i+1)) - w (mesh N i)) : ℝ) : ℂ) := by
    simp only [brownSum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_exp]
  rw [he, Complex.ofReal_re]

private def term (W : Ω → C(ℝ,ℝ)) (x y : ℝ) (N i j : ℕ) (ω : Ω) :=
  (Real.exp (x * mesh N i) * Real.exp (y * mesh N j)) *
    (inc W N i ω * inc W N j ω)

omit [MeasurableSpace Ω] in
private theorem step_product (N : ℕ) (W : Ω → C(ℝ,ℝ)) (x y : ℝ) (ω : Ω) :
    (brownSum N (W ω) x).re * (brownSum N (W ω) y).re =
      (1-Real.pi/4) * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, term W x y N i j ω := by
  rw [step_real, step_real, mul_mul_mul_comm, ← pow_two,
    Real.sq_sqrt (by linarith [Real.pi_le_four] : 0 ≤ 1-Real.pi/4), Finset.sum_mul_sum]
  refine congrArg ((1 - Real.pi / 4) * ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_)
  exact mul_mul_mul_comm _ _ _ _

include hi in
private theorem term_integrable (x y : ℝ) (hN : 0 < N)
    (ha : i ∈ Finset.range N) (hb : j ∈ Finset.range N) :
    Integrable (term W x y N i j) μ :=
  (inc_integrable hi hN (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)).const_mul _

include hi in
theorem integrable_product (x y : ℝ) (hN : 0 < N) :
    Integrable (fun ω => (brownSum N (W ω) x).re * (brownSum N (W ω) y).re) μ := by
  simp_rw [step_product]
  exact (integrable_finset_sum _ (fun i ha =>
    integrable_finset_sum _ (fun j hb => term_integrable hi x y hN ha hb))).const_mul _

include hi in
theorem integrable_sq (x : ℝ) (hN : 0 < N) :
    Integrable (fun ω => (brownSum N (W ω) x).re ^ 2) μ := by
  simpa only [pow_two] using integrable_product hi x x hN

include hi hc in
theorem covariance_sum (x y : ℝ) (hN : 0 < N) :
    (∫ ω, (brownSum N (W ω) x).re * (brownSum N (W ω) y).re ∂μ) =
      (1 - Real.pi/4) * ∑ i ∈ Finset.range N, width N * Real.exp ((x+y) * mesh N i) := by
  simp_rw [step_product]
  rw [integral_const_mul, integral_finset_sum _
    (fun i ha => integrable_finset_sum _ (fun j hb => term_integrable hi x y hN ha hb))]
  refine congrArg ((1 - Real.pi / 4) * ·) (Finset.sum_congr rfl fun i ha => ?_)
  rw [integral_finset_sum _ (fun j hb => term_integrable hi x y hN ha hb)]
  calc
    _ = ∑ j ∈ Finset.range N, if i = j then width N * Real.exp ((x+y) * mesh N i) else 0 := by
      refine Finset.sum_congr rfl fun j hb => ?_
      unfold term
      rw [integral_const_mul, inc_cov hi hc hN (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)]
      split
      · rename_i he
        rw [← he, add_mul, Real.exp_add, mul_comm _ (width N)]
      · exact mul_zero _
    _ = _ := by rw [Finset.sum_ite_eq, if_pos ha]

include hi hc in
/-- Convergence of the second moments of the defining Brownian sums. -/
theorem tendsto_covariance (x y : ℝ) :
    Tendsto (fun N => ∫ ω,
      (brownSum N (W ω) x).re * (brownSum N (W ω) y).re ∂μ)
      atTop (𝓝 (Kernel.covariance x y)) := by
  have h := (riemann (f := fun u => Real.exp ((x+y)*u)) (by fun_prop)).const_mul
    (1 - Real.pi / 4)
  unfold Kernel.covariance Kernel.moment
  simp only [pow_zero, one_mul]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (covariance_sum hi hc x y hN).symm

end Window.BrownianSteps
