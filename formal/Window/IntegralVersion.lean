import Window.Gaussian
import Window.Kernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# An entire version of the stochastic integral

For a continuous path the integration-by-parts formula defines an entire
function of z. For a Brownian path the mean-square error of the specified
left sums is O(1/N). This constructs an IntegralVersion from a Brownian
motion without assuming a stochastic integration library.
-/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology Window.Derivatives

namespace Window.PathIntegral
open Window.Derivatives Window.Targets

private def a : ℝ := Real.sqrt (1 - Real.pi / 4)
private def f (z : ℂ) (v : ℝ) := Complex.exp (z * v)
private def df (z : ℂ) (v : ℝ) := f z v * z

/-- Deterministic integration by parts, valid for each continuous path. -/
def transform (w : C(ℝ,ℝ)) (z : ℂ) : ℂ :=
  a * (f z 1 * w 1 - f z (1/2) * w (1/2) -
    (∫ v in (1/2:ℝ)..1, f z v * (w v : ℂ)) * z)

private theorem parametric (w : C(ℝ,ℝ)) :
    Differentiable ℂ (fun z => ∫ v in (1/2:ℝ)..1, f z v * (w v : ℂ)) := by
  intro z
  let F := fun (u : ℂ) (v : ℝ) => f u v * (w v : ℂ)
  let D := fun (u : ℂ) (v : ℝ) => f u v * v * (w v : ℂ)
  have hc (u) : Continuous (F u) := by unfold F f; fun_prop
  have hc' (u) : Continuous (D u) := by unfold D f; fun_prop
  have hd (u v) : HasDerivAt (fun b => F b v) (D u v) u := by
    simpa only [F,D,f,one_mul] using
      (((hasDerivAt_id' u).mul_const (v : ℂ)).cexp.mul_const (w v : ℂ))
  have hb : Continuous (fun p : ℂ × ℝ => D p.1 p.2) := by unfold D f; fun_prop
  obtain ⟨B,hB⟩ := ((isCompact_closedBall z 1).prod
    (isCompact_Icc (a := (1/2:ℝ)) (b := 1))).exists_bound_of_continuousOn hb.continuousOn
  simp_rw [intervalIntegral.integral_of_le (show (1/2:ℝ) ≤ 1 by norm_num)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (1/2:ℝ) 1)) (F := F) (F' := D)
    (x₀ := z) (bound := fun _ => B) (show (0:ℝ) < 1 by norm_num)
    (Eventually.of_forall fun u => (hc u).aestronglyMeasurable)
    (hc z).integrableOn_Ioc (hc' z).aestronglyMeasurable ?_
    (continuous_const.integrableOn_Ioc) ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    intro u hu
    exact hB (u,v) ⟨ball_subset_closedBall hu,Ioc_subset_Icc_self hv⟩
  · exact Eventually.of_forall fun v u _ => hd u v

theorem entire_transform (w : C(ℝ,ℝ)) : Differentiable ℂ (transform w) := by
  have hf (v : ℝ) : Differentiable ℂ (fun z => f z v) :=
    Complex.differentiable_exp.comp (differentiable_id.mul_const (v:ℂ))
  exact ((((hf 1).mul_const _).sub ((hf (1/2)).mul_const _)).sub
    ((parametric w).mul differentiable_id)).const_mul _

def version (w : C(ℝ,ℝ)) : Entire :=
  ⟨⟨transform w,(entire_transform w).continuous⟩,entire_transform w⟩

theorem continuous_version : Continuous version := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(ℝ,ℝ) × ℂ => transform p.1 p.2)
  have hi : Continuous (fun p : C(ℝ,ℝ) × ℂ =>
      ∫ v in (1/2:ℝ)..1, f p.2 v * (p.1 v : ℂ)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry f
    fun_prop
  unfold transform
  apply Continuous.mul continuous_const
  apply Continuous.sub
  · unfold f
    fun_prop
  · exact hi.mul continuous_snd

theorem version_real (w : C(ℝ,ℝ)) (x : ℝ) : ((version w).val x).im = 0 := by
  let q := fun v : ℝ => Real.exp (x*v) * w v
  have h (v : ℝ) : f x v * (w v:ℂ) = (q v:ℂ) := by
    simp only [q,Complex.ofReal_mul,Complex.ofReal_exp,f]
  change (transform w x).im = 0
  unfold transform
  simp_rw [h,intervalIntegral.integral_of_le (show (1/2:ℝ) ≤ 1 by norm_num),
    integral_complex_ofReal]
  simp

variable {N i : ℕ}

private theorem mesh_first (N : ℕ) : mesh N 0 = 1/2 := by simp [mesh]

private theorem mesh_last (hn : 0 < N) : mesh N N = 1 := by
  have hp : 0 < (N:ℝ) := by positivity
  unfold mesh
  field_simp
  ring

private theorem mesh_width (N i : ℕ) :
    mesh N (i+1) - mesh N i = 1 / (2 * (N:ℝ)) := by
  unfold mesh
  push_cast
  ring

private theorem mesh_mono (N : ℕ) : Monotone (mesh N) :=
  fun _ _ h => add_le_add_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h)
    (by positivity : (0:ℝ) ≤ 2*N)) _

private theorem mesh_mem (hn : 0 < N) (hi : i ≤ N) : mesh N i ∈ Icc (0:ℝ) 1 := by
  have h1 := mesh_mono N (Nat.zero_le i)
  have h2 := mesh_mono N hi
  rw [mesh_first] at h1
  rw [mesh_last hn] at h2
  exact ⟨by linarith, h2⟩

private def err (w : C(ℝ,ℝ)) (z : ℂ) (r v : ℝ) : ℂ :=
  df z v * ((w v : ℂ) - (w r : ℂ))

private theorem err_cont (w : C(ℝ,ℝ)) (z : ℂ) (r : ℝ) :
    Continuous (err w z r) := by unfold err df f; fun_prop

private theorem step_error (w : C(ℝ,ℝ)) (z : ℂ) (l r : ℝ) :
    f z l * ((w r : ℂ) - (w l : ℂ)) =
      (f z r * w r - f z l * w l) - (∫ v in l..r, f z v * (w v : ℂ)) * z +
      ∫ v in l..r, err w z r v := by
  have hd (v : ℝ) : HasDerivAt (f z) (df z v) v := by
    have hx := ((hasDerivAt_id' (v:ℂ)).const_mul z).cexp
    rw [mul_one] at hx
    exact hx.comp_ofReal
  have hc : Continuous (df z) := by unfold df f; fun_prop
  have hp : Continuous (fun v : ℝ => (f z v * (w v : ℂ)) * z) := by unfold f; fun_prop
  have he (v : ℝ) : err w z r v =
      (f z v * (w v : ℂ)) * z - df z v * (w r : ℂ) := by
    unfold err df
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub (hp.intervalIntegrable _ _)
      ((hc.mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      (hc.intervalIntegrable l r)]
  ring

private theorem error_identity (w : C(ℝ,ℝ)) (z : ℂ) (hn : 0 < N) :
    brownSum N w z - transform w z =
      (a:ℂ) * ∑ i ∈ Finset.range N, ∫ v in mesh N i..mesh N (i+1),
        err w z (mesh N (i+1)) v := by
  have htel := Finset.sum_range_sub (fun i => f z (mesh N i) * (w (mesh N i) : ℂ)) N
  have hc : Continuous (fun v : ℝ => f z v * (w v : ℂ)) := by unfold f; fun_prop
  have hi := intervalIntegral.sum_integral_adjacent_intervals (a := mesh N)
    (μ := volume) (n := N) (fun _ _ => hc.intervalIntegrable _ _)
  change (a:ℂ) * (∑ i ∈ Finset.range N, f z (mesh N i) *
    ((w (mesh N (i+1)) - w (mesh N i) : ℝ) : ℂ)) - transform w z = _
  simp_rw [Complex.ofReal_sub,step_error]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,htel,← Finset.sum_mul,
    hi,mesh_first,mesh_last hn,transform]
  ring

private theorem linearize (g : ℝ → ℂ) (hg : Continuous g)
    (b : ℝ) (hb : 0 ≤ b) {l r : ℝ} (hlr : l ≤ r) :
    2*b * ‖∫ v in l..r, g v‖ ≤ (r-l) * b^2 + ∫ v in l..r, ‖g v‖^2 := by
  have h₁ : Continuous (fun v => 2*b * ‖g v‖) := continuous_const.mul hg.norm
  have h₂ : Continuous (fun v => b^2 + ‖g v‖^2) := continuous_const.add (hg.norm.pow 2)
  have hle : ∀ v ∈ Icc l r, 2*b * ‖g v‖ ≤ b^2 + ‖g v‖^2 :=
    fun v _ => by nlinarith [sq_nonneg (b - ‖g v‖)]
  have h := intervalIntegral.integral_mono_on (μ := volume) hlr
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _) hle
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    intervalIntegrable_const ((hg.norm.pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hlr)
    (by positivity : 0 ≤ 2*b)).trans h

private def energy (w : C(ℝ,ℝ)) (z : ℂ) (N i : ℕ) :=
  ∫ v in mesh N i..mesh N (i+1), ‖err w z (mesh N (i+1)) v‖^2

private theorem error_sq (w : C(ℝ,ℝ)) (z : ℂ) (hn : 0 < N) :
    ‖brownSum N w z - transform w z‖^2 ≤
      ‖(a:ℂ)‖^2 * ∑ i ∈ Finset.range N, energy w z N i := by
  rw [error_identity w z hn, norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  let q := fun i => ∫ v in mesh N i..mesh N (i+1), err w z (mesh N (i+1)) v
  let b := ‖∑ i ∈ Finset.range N, q i‖
  have hb : 0 ≤ b := norm_nonneg _
  have he : 2*b*b ≤ (1/2) * b^2 + ∑ i ∈ Finset.range N, energy w z N i := by
    calc
      _ ≤ 2*b * ∑ i ∈ Finset.range N, ‖q i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ∑ i ∈ Finset.range N,
          ((mesh N (i+1) - mesh N i)*b^2 + energy w z N i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => linearize _ (err_cont w z _) b hb
          (mesh_mono N (Nat.le_succ i))
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_range_sub,
          mesh_first,mesh_last hn]
        ring
  change b^2 ≤ _
  nlinarith [sq_nonneg b]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Ω → C(ℝ,ℝ)}

private theorem increment (hw : Brownian μ W) {v r : ℝ} (h₀ : 0 ≤ v)
    (hle : v ≤ r) (h₁ : r ≤ 1) :
    Integrable (fun ω => (W ω v - W ω r)^2) μ ∧
    (∫ ω, (W ω v - W ω r)^2 ∂μ) = r-v := by
  have hv : v ∈ Icc (0:ℝ) 1 := ⟨h₀, hle.trans h₁⟩
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨h₀.trans hle,h₁⟩
  obtain ⟨hvi,hvs⟩ := Gaussian.brownian_second hw v hv
  obtain ⟨hri,hrs⟩ := Gaussian.brownian_second hw r hr
  have hi := Gaussian.brownian_product hw v r hv hr
  refine ⟨(hvi.sub hri).integrable_sq, ?_⟩
  have he (x y : ℝ) : (x-y)^2 = x^2 + y^2 - 2*(x*y) := by ring
  simp_rw [he]
  rw [integral_sub (f := fun ω => (W ω v)^2 + (W ω r)^2)
    (g := fun ω => 2 * (W ω v * W ω r))
    (hvi.integrable_sq.add hri.integrable_sq) (hi.const_mul _),
    integral_add hvi.integrable_sq hri.integrable_sq,hvs,hrs,integral_const_mul,
    Gaussian.brownian_cov hw v r hv hr,min_eq_left hle]
  ring

private theorem cell_moment (hw : Brownian μ W) (z : ℂ) {l r : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    {B : ℝ} (hB : ∀ v ∈ Icc (0:ℝ) 1, ‖df z v‖ ≤ B) :
    Integrable (fun ω => ∫ v in l..r, ‖err (W ω) z r v‖^2) μ ∧
    (∫ ω, (∫ v in l..r, ‖err (W ω) z r v‖^2) ∂μ) ≤ B^2 * (r-l)^2 := by
  borelize C(ℝ, ℝ)
  let U := fun v ω => ‖err (W ω) z r v‖^2
  let ν := volume.restrict (Ioc l r)
  haveI : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hm : Measurable (Function.uncurry U) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · exact fun ω => (err_cont (W ω) z r).norm.pow 2
    · intro v
      have hc : Continuous (fun w : C(ℝ,ℝ) => ‖err w z r v‖^2) := by
        unfold err
        fun_prop
      exact hc.measurable.comp hw.1
  have hu (v) (hv : v ∈ Ioc l r) :
      Integrable (U v) μ ∧ (∫ ω, U v ω ∂μ) ≤ B^2 * (r-l) := by
    have h0 := hl.trans hv.1.le
    have hi := increment hw h0 hv.2 hr
    have eq : U v = fun ω => ‖df z v‖^2 * (W ω v - W ω r)^2 := by
      funext ω
      simp only [U,err,← Complex.ofReal_sub,norm_mul,mul_pow,Complex.norm_real,
        Real.norm_eq_abs,sq_abs]
    rw [eq]
    refine ⟨hi.1.const_mul _, ?_⟩
    rw [integral_const_mul,hi.2]
    exact mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (hB v ⟨h0,hv.2.trans hr⟩) _)
      (sub_le_sub_left hv.1.le _) (sub_nonneg.mpr hv.2) (sq_nonneg _)
  have he (v ω) : ‖U v ω‖ = U v ω := Real.norm_of_nonneg (sq_nonneg _)
  have hmem : ∀ᵐ v ∂ν, v ∈ Ioc l r := ae_restrict_mem measurableSet_Ioc
  have ha : Integrable (Function.uncurry U) (ν.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨hmem.mono (fun v hv => (hu v hv).1),?_⟩
    simp only [Function.uncurry_apply_pair,he]
    refine (integrable_const (B^2*(r-l))).mono'
      (hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable) ?_
    filter_upwards [hmem] with v hv
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    exact (hu v hv).2
  simp_rw [intervalIntegral.integral_of_le hlr]
  refine ⟨ha.integral_prod_right, ?_⟩
  change (∫ ω, ∫ v, U v ω ∂ν ∂μ) ≤ _
  rw [← integral_integral_swap ha]
  refine (integral_mono_ae ha.integral_prod_left (integrable_const (B^2*(r-l)))
    (hmem.mono fun v hv => (hu v hv).2)).trans ?_
  unfold ν
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hlr),smul_eq_mul]
  exact le_of_eq (by ring)

private theorem error_moment (hw : Brownian μ W) (z : ℂ)
    {B : ℝ} (hB : ∀ v ∈ Icc (0:ℝ) 1, ‖df z v‖ ≤ B) (hn : 0 < N) :
    Integrable (fun ω => ‖brownSum N (W ω) z - transform (W ω) z‖^2) μ ∧
    (∫ ω, ‖brownSum N (W ω) z - transform (W ω) z‖^2 ∂μ) ≤
      (‖(a:ℂ)‖^2 * B^2 / 4) / N := by
  borelize C(ℝ,ℝ)
  have hcell (i : ℕ) (hi : i ∈ Finset.range N) :
      Integrable (fun ω => energy (W ω) z N i) μ ∧
      (∫ ω, energy (W ω) z N i ∂μ) ≤ B^2 * (1 / (2 * (N:ℝ)))^2 := by
    have hi' := Finset.mem_range.mp hi
    have h := cell_moment hw z (mesh_mem hn hi'.le).1 (mesh_mono N (Nat.le_succ i))
      (mesh_mem hn hi').2 hB
    rw [mesh_width] at h
    exact h
  have hdom : Integrable (fun ω =>
      ‖(a:ℂ)‖^2 * ∑ i ∈ Finset.range N, energy (W ω) z N i) μ :=
    (integrable_finset_sum _ (fun i hi => (hcell i hi).1)).const_mul _
  have hc : Continuous (fun w : C(ℝ,ℝ) => ‖brownSum N w z - transform w z‖^2) := by
    have htr : Continuous (fun w : C(ℝ,ℝ) => transform w z) :=
      (continuous_eval_const z).comp (continuous_subtype_val.comp continuous_version)
    unfold brownSum
    apply Continuous.pow
    apply Continuous.norm
    exact Continuous.sub (by fun_prop) htr
  have hi : Integrable (fun ω => ‖brownSum N (W ω) z - transform (W ω) z‖^2) μ := by
    refine hdom.mono' (hc.measurable.comp hw.1).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => (Real.norm_of_nonneg (sq_nonneg _)).le.trans
      (error_sq (W ω) z hn)
  refine ⟨hi,(integral_mono hi hdom (fun ω => error_sq (W ω) z hn)).trans ?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun i hi => (hcell i hi).1)]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_card_nsmul _ _ _ (fun i hi => (hcell i hi).2)) (sq_nonneg _)).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  have hnp : (0:ℝ) < N := by positivity
  exact le_of_eq (by field_simp; ring)

private theorem single_step (hw : Brownian μ W) (z : ℂ) :
    Integrable (fun ω => ‖brownSum 1 (W ω) z‖^2) μ := by
  have hi := (increment hw (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1)
    le_rfl).1
  have he (ω : Ω) : ‖brownSum 1 (W ω) z‖^2 =
      (‖(a:ℂ)‖^2 * ‖f z (1/2)‖^2) * (W ω (1/2) - W ω 1)^2 := by
    rw [brownSum,Finset.sum_range_one,mesh_first,zero_add,mesh_last (by decide : 0<1),
      norm_mul,norm_mul,mul_pow,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      sub_sq_comm,← mul_assoc]
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,a,f]
  simp_rw [he]
  exact hi.const_mul _

/-- For every Brownian motion as specified by the paper, the pathwise
integration-by-parts map is an entire version of its stochastic integral. -/
theorem integral_version (hw : Brownian μ W) :
    IntegralVersion μ W (fun ω => version (W ω)) := by
  borelize C(ℝ,ℝ)
  refine ⟨hw,continuous_version.measurable.comp hw.1,
    Eventually.of_forall fun ω x => version_real (W ω) x,?_⟩
  intro z
  have hc : Continuous (df z) := by unfold df f; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨?_, fun N hn => (error_moment hw z hB hn).1, ?_⟩
  · have hm : Measurable (fun ω => transform (W ω) z) := by
      have ht : Continuous (fun w : C(ℝ,ℝ) => transform w z) :=
        (continuous_eval_const z).comp (continuous_subtype_val.comp continuous_version)
      exact ht.measurable.comp hw.1
    have hd := (error_moment hw z hB (show 0 < 1 by decide)).1
    refine (((single_step hw z).const_mul 2).add (hd.const_mul 2)).mono'
      (hm.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with ω
    let X := brownSum 1 (W ω) z
    let Y := transform (W ω) z
    change ‖‖Y‖^2‖ ≤ 2 * ‖X‖^2 + 2 * ‖X - Y‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb : ‖Y‖ ≤ ‖X‖ + ‖X - Y‖ := by
      simpa using norm_sub_le X (X - Y)
    nlinarith [sq_nonneg (‖X‖ - ‖X - Y‖),pow_le_pow_left₀ (norm_nonneg _) hb 2]
  · have hl : Tendsto (fun N : ℕ => (‖(a:ℂ)‖^2 * B^2 / 4) / N) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.const_div_atTop _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
    · exact Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)
    · exact (eventually_gt_atTop (0:ℕ)).mono fun N hn => (error_moment hw z hB hn).2

end Window.PathIntegral
