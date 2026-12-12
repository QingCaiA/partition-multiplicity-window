import Window.Kernel
import Window.Targets
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Recovering derivative moments from the undifferentiated second moment

For a smooth real process with second moment kernel K(x+y), forward differences
are Cauchy in L². The two-variable estimate below uses the mean value theorem
twice, allowing the two step sizes to go to zero at unrelated rates. Almost sure
subsequence convergence then identifies the L² derivative with the pathwise one.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Window.Brownian

open Window.Kernel Window.Derivatives

private def k (r : ℕ) (x : ℝ) := (1 - Real.pi / 4) * moment r x

private theorem kd (r : ℕ) (x : ℝ) : HasDerivAt (k r) (k (r+1) x) x :=
  (moment_hasDerivAt r x).const_mul _

private theorem kd_add (r : ℕ) (x y : ℝ) :
    HasDerivAt (fun u => k r (u+y)) (k (r+1) (x+y)) x := by
  simpa only [Function.comp_def, mul_one] using
    (kd r (x+y)).comp x ((hasDerivAt_id' x).add_const y)

private def step (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

private theorem step_zero : Tendsto step atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem step_punctured : Tendsto step atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ step_zero
    (Eventually.of_forall fun n => (step_pos n).ne')

section Hilbert

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def quot (u : ℝ → V) (x : ℝ) (i : ℕ) := (step i)⁻¹ • (u (x+step i) - u x)

private theorem double_mvt {u : ℝ → V} {r : ℕ}
    (hu : ∀ x y, ⟪u x, u y⟫_ℝ = k r (x+y)) (x : ℝ) (i j : ℕ) :
    ∃ z ∈ Icc (x+x) (x+x+step i+step j),
      ⟪quot u x i, quot u x j⟫_ℝ = k (r+2) z := by
  let g := fun y => k r (y+(x+step j)) - k r (y+x)
  let g' := fun y => k (r+1) (y+(x+step j)) - k (r+1) (y+x)
  have hg (y) : HasDerivAt g (g' y) y := (kd_add _ _ _).sub (kd_add _ _ _)
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope g g'
    (lt_add_of_pos_right x (step_pos i))
    ((continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt).continuousOn)
    (fun y _ => hg y)
  have hb' (b) : HasDerivAt (fun y => k (r+1) (a+y)) (k (r+2) (a+b)) b := by
    simpa only [Function.comp_def, mul_one] using
      (kd (r+1) (a+b)).comp b ((hasDerivAt_id' b).const_add a)
  obtain ⟨b,hb,he'⟩ := exists_hasDerivAt_eq_slope (fun y => k (r+1) (a+y))
    (fun y => k (r+2) (a+y)) (lt_add_of_pos_right x (step_pos j))
    ((continuous_iff_continuousAt.mpr fun y => (hb' y).continuousAt).continuousOn)
    (fun y _ => hb' y)
  refine ⟨a+b, ⟨add_le_add ha.1.le hb.1.le, by linarith [ha.2,hb.2]⟩, ?_⟩
  change k (r+2) (a+b) = g' a / (x+step j-x) at he'
  rw [he', he]
  simp only [quot, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, hu, g, add_sub_cancel_left, div_eq_mul_inv]
  ring

private theorem inner_limit {u : ℝ → V} {r : ℕ}
    (hu : ∀ x y, ⟪u x, u y⟫_ℝ = k r (x+y)) (x : ℝ)
    {ι : Type*} {l : Filter ι} {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) :
    Tendsto (fun i => ⟪quot u x (m i), quot u x (n i)⟫_ℝ) l (𝓝 (k (r+2) (x+x))) := by
  choose z hz he using fun i => double_mvt hu x (m i) (n i)
  have hupper : Tendsto (fun i => x+x+step (m i)+step (n i)) l (𝓝 (x+x)) := by
    simpa only [add_zero,Function.comp_def] using
      ((tendsto_const_nhds (x := x+x)).add (step_zero.comp hm)).add (step_zero.comp hn)
  have hlim : Tendsto z l (𝓝 (x+x)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun i => (hz i).1) (fun i => (hz i).2)
  exact ((kd _ _).continuousAt.tendsto.comp hlim).congr (fun i => (he i).symm)

private theorem quot_cauchy {u : ℝ → V} {r : ℕ}
    (hu : ∀ x y, ⟪u x, u y⟫_ℝ = k r (x+y)) (x : ℝ) : CauchySeq (quot u x) := by
  have h₁ : Tendsto (fun a : ℕ × ℕ => a.1) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have h₂ : Tendsto (fun a : ℕ × ℕ => a.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have h := ((inner_limit hu x h₁ h₁).sub (inner_limit hu x h₂ h₁)).sub
    ((inner_limit hu x h₁ h₂).sub (inner_limit hu x h₂ h₂))
  have hd : Tendsto (fun a : ℕ × ℕ => ‖quot u x a.1 - quot u x a.2‖^2)
      atTop (𝓝 0) := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
    simpa only [sub_self] using h
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hd.sqrt

private def JetProperty (base u : ℝ → V) (r : ℕ) : Prop :=
  ∀ (Z : V) (s : ℕ) (y : ℝ), (∀ x, ⟪base x, Z⟫_ℝ = k s (x+y)) →
    ∀ x, ⟪u x, Z⟫_ℝ = k (r+s) (x+y)

private theorem pair_jet {base u v : ℝ → V} {r s : ℕ}
    (hbase : ∀ x y, ⟪base x, base y⟫_ℝ = k 0 (x+y))
    (hu : JetProperty base u r) (hv : JetProperty base v s) :
    ∀ x y, ⟪u x, v y⟫_ℝ = k (r+s) (x+y) := by
  intro x y
  apply hu (v y) s y _ x
  intro z
  rw [real_inner_comm, add_comm z y]
  simpa only [Nat.add_zero] using hv (base z) 0 z (fun w => hbase w z) y

private theorem next_jet {base u v : ℝ → V} {r : ℕ}
    (hu : JetProperty base u r)
    (hv : ∀ x, Tendsto (quot u x) atTop (𝓝 (v x))) :
    JetProperty base v (r+1) := by
  intro Z s y hZ x
  have h := (kd_add (r+s) x y).tendsto_slope_zero.comp step_punctured
  rw [Nat.add_right_comm r 1 s]
  refine tendsto_nhds_unique ((hv x).inner (tendsto_const_nhds (x := Z))) ?_
  simpa only [Function.comp_def, quot, real_inner_smul_left, inner_sub_left,
    hu Z s y hZ, smul_eq_mul] using h

end Hilbert

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private def sample (G : Ω → Entire) (r : ℕ) (x : ℝ) (ω : Ω) :=
  iteratedDeriv r (realTrace (G ω)) x

omit [MeasurableSpace Ω] in
private theorem sample_deriv (G : Ω → Entire) (r : ℕ) (x : ℝ) (ω : Ω) :
    HasDerivAt (fun y => sample G r y ω) (sample G (r+1) x ω) x := by
  unfold sample
  rw [iteratedDeriv_succ]
  have hd : DifferentiableAt ℝ (iteratedDeriv r (realTrace (G ω))) x := by
    rw [iteratedDeriv_realTrace]
    exact (entire_iteratedDeriv (G ω) r (x : ℂ)).hasDerivAt.real_of_complex.differentiableAt
  exact hd.hasDerivAt

private theorem identify {G : Ω → Entire} {u : ℝ → Lp ℝ 2 μ} {r : ℕ}
    (hu : ∀ x, (u x : Ω → ℝ) =ᵐ[μ] sample G r x)
    (x : ℝ) {v : Lp ℝ 2 μ} (hv : Tendsto (quot u x) atTop (𝓝 v)) :
    (v : Ω → ℝ) =ᵐ[μ] sample G (r+1) x := by
  obtain ⟨ns,hns,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hq (n : ℕ) : ∀ᵐ ω ∂μ, (quot u x n) ω =
      (step n)⁻¹ • (sample G r (x+step n) ω - sample G r x ω) := by
    filter_upwards [Lp.coeFn_smul ((step n)⁻¹) (u (x+step n) - u x),
      Lp.coeFn_sub (u (x+step n)) (u x), hu (x+step n), hu x] with ω ha hb hc hd
    unfold quot
    rw [ha, Pi.smul_apply, hb, Pi.sub_apply, hc, hd]
  filter_upwards [hlim, ae_all_iff.mpr hq] with ω hw hall
  refine tendsto_nhds_unique hw ?_
  apply (((sample_deriv G r x ω).tendsto_slope_zero.comp step_punctured).comp
    hns.tendsto_atTop).congr
  exact fun i => (hall (ns i)).symm

private theorem make_jet {G : Ω → Entire} {base : ℝ → Lp ℝ 2 μ}
    (hbase : ∀ x y, ⟪base x, base y⟫_ℝ = k 0 (x+y))
    (hrep : ∀ x, (base x : Ω → ℝ) =ᵐ[μ] sample G 0 x) (r : ℕ) :
    ∃ u : ℝ → Lp ℝ 2 μ, JetProperty base u r ∧
      ∀ x, (u x : Ω → ℝ) =ᵐ[μ] sample G r x := by
  induction r with
  | zero =>
    exact ⟨base, fun Z s y hZ x => by simpa only [zero_add] using hZ x, hrep⟩
  | succ r ih =>
    obtain ⟨u,hu,he⟩ := ih
    choose v hv using fun x =>
      cauchySeq_tendsto_of_complete (quot_cauchy (pair_jet hbase hu hu) x)
    exact ⟨v, next_jet hu hv, fun x => identify he x (hv x)⟩

private theorem inner_integral {u v : Lp ℝ 2 μ} {A B : Ω → ℝ}
    (ha : (u : Ω → ℝ) =ᵐ[μ] A) (hb : (v : Ω → ℝ) =ᵐ[μ] B) :
    ⟪u,v⟫_ℝ = ∫ ω, A ω * B ω ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha,hb] with ω h₁ h₂
  simp only [h₁,h₂,RCLike.inner_apply,starRingEnd_apply,star_trivial,mul_comm]

/-- Only real second moments at order zero are assumed. All higher derivative
products are integrable, and their expectations are the mixed kernel derivatives. -/
theorem derivatives_from_base (G : Ω → Entire)
    (hsq : ∀ x, MemLp (fun ω => realTrace (G ω) x) 2 μ)
    (hcov : ∀ x y, (∫ ω, realTrace (G ω) x * realTrace (G ω) y ∂μ) = covariance x y)
    (x y : ℝ) (r s : ℕ) :
    let F := fun ω => iteratedDeriv r (realTrace (G ω)) x * iteratedDeriv s (realTrace (G ω)) y
    Integrable F μ ∧ (∫ ω, F ω ∂μ) =
      (1-Real.pi/4) * ∫ v in (1/2:ℝ)..1, v^(r+s) * Real.exp ((x+y)*v) := by
  let base (z : ℝ) := (hsq z).toLp _
  have hrep (z : ℝ) : (base z : Ω → ℝ) =ᵐ[μ] sample G 0 z := by
    refine (hsq z).coeFn_toLp.trans (Eventually.of_forall ?_)
    intro ω
    simp [sample]
  have hbase (a b : ℝ) : ⟪base a,base b⟫_ℝ = k 0 (a+b) :=
    (inner_integral (hsq a).coeFn_toLp (hsq b).coeFn_toLp).trans (hcov a b)
  obtain ⟨u,hu,heu⟩ := make_jet hbase hrep r
  obtain ⟨v,hv,hev⟩ := make_jet hbase hrep s
  constructor
  · exact ((Lp.memLp (u x)).ae_eq (heu x)).integrable_mul ((Lp.memLp (v y)).ae_eq (hev y))
  · exact (inner_integral (heu x) (hev y)).symm.trans (pair_jet hbase hu hv x y)

open Window.Targets
open scoped Window.Derivatives

theorem realTrace_memLp {W : Ω → C(ℝ,ℝ)} {G : Ω → Entire}
    (hG : IntegralVersion μ W G) (x : ℝ) :
    MemLp (fun ω => realTrace (G ω) x) 2 μ := by
  have hc : Continuous (fun f : Entire => realTrace f x) :=
    Complex.continuous_re.comp ((continuous_eval_const (x : ℂ)).comp continuous_subtype_val)
  have hm : AEStronglyMeasurable (fun ω => realTrace (G ω) x) μ :=
    (hc.measurable.comp hG.2.1).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  apply ((hG.2.2.2 x).1).mono'
  · exact (hm.norm.pow 2)
  · refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) _

/-- The full derivative target reduces to the order-zero covariance identity
for the Brownian integral in the paper. No differentiability of expectations
or uniform integrability of derivative samples is part of the hypothesis. -/
theorem derivativeCovariance_of_covariance
    (hzero : ∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
      (W : S → C(ℝ,ℝ)) (G : S → Entire), IntegralVersion ν W G →
      ∀ x y, (∫ ω, realTrace (G ω) x * realTrace (G ω) y ∂ν) = covariance x y) :
    DerivativeCovariance := by
  intro S m ν hν W G hG
  exact derivatives_from_base G (realTrace_memLp hG) (hzero S ν W G hG)

section Approximation

variable {W : Ω → C(ℝ,ℝ)} {G : Ω → Entire}

private theorem brownSum_memLp (hG : IntegralVersion μ W G)
    (hi : ∀ N : ℕ, 0 < N → ∀ x : ℝ,
      Integrable (fun ω => ((brownSum N (W ω) x).re)^2) μ) (N : ℕ) (x : ℝ) :
    MemLp (fun ω => (brownSum N (W ω) x).re) 2 μ := by
  borelize C(ℝ, ℝ)
  have hc : Continuous (fun w : C(ℝ,ℝ) => (brownSum N w x).re) := by
    unfold brownSum
    fun_prop
  have hm : AEStronglyMeasurable (fun ω => (brownSum N (W ω) x).re) μ :=
    (hc.measurable.comp hG.1.1).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  rcases Nat.eq_zero_or_pos N with h|h
  · simp [h,brownSum]
  · exact hi N h x

private theorem brownSum_L2 (hG : IntegralVersion μ W G)
    (hi : ∀ N : ℕ, 0 < N → ∀ x : ℝ,
      Integrable (fun ω => ((brownSum N (W ω) x).re)^2) μ) (x : ℝ) :
    Tendsto (fun N => (brownSum_memLp hG hi N x).toLp _) atTop
      (𝓝 ((realTrace_memLp hG x).toLp _)) := by
  let u (N : ℕ) := (brownSum_memLp hG hi N x).toLp _
  let v := (realTrace_memLp hG x).toLp _
  have hle : ∀ᶠ N in atTop, ‖u N - v‖ ^ 2 ≤
      ∫ ω, ‖brownSum N (W ω) x - (G ω).val x‖ ^ 2 ∂μ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    let D := fun ω => (brownSum N (W ω) x - (G ω).val x).re
    have hd : ((u N - v : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] D := by
      filter_upwards [Lp.coeFn_sub (u N) v, (brownSum_memLp hG hi N x).coeFn_toLp,
        (realTrace_memLp hG x).coeFn_toLp] with ω ha hb hc
      rw [ha, Pi.sub_apply]
      exact congrArg₂ (· - ·) hb hc
    have hD := (Lp.memLp (u N - v)).ae_eq hd
    rw [← real_inner_self_eq_norm_sq, inner_integral hd hd]
    refine integral_mono (hD.integrable_mul hD) ((hG.2.2.2 x).2.1 N hN) ?_
    intro ω
    change D ω * D ω ≤ ‖brownSum N (W ω) x - (G ω).val x‖ ^ 2
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have ht : Tendsto (fun N => ‖u N - v‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hG.2.2.2 x).2.2
      (Eventually.of_forall fun _ => sq_nonneg _) hle
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, dist_eq_norm] using ht.sqrt

/-- Passing to the second moments of the integral only needs L² convergence
at each argument separately, even though both approximations use the same path. -/
theorem covariance_of_brownSum (hG : IntegralVersion μ W G)
    (hi : ∀ N : ℕ, 0 < N → ∀ x : ℝ,
      Integrable (fun ω => ((brownSum N (W ω) x).re)^2) μ)
    (x y : ℝ)
    (hl : Tendsto (fun N => ∫ ω, (brownSum N (W ω) x).re * (brownSum N (W ω) y).re ∂μ)
      atTop (𝓝 (covariance x y))) :
    (∫ ω, realTrace (G ω) x * realTrace (G ω) y ∂μ) = covariance x y := by
  have h := (brownSum_L2 hG hi x).inner (𝕜 := ℝ) (brownSum_L2 hG hi y)
  rw [← inner_integral (realTrace_memLp hG x).coeFn_toLp (realTrace_memLp hG y).coeFn_toLp]
  refine tendsto_nhds_unique (h.congr ?_) hl
  exact fun N => inner_integral (brownSum_memLp hG hi N x).coeFn_toLp
    (brownSum_memLp hG hi N y).coeFn_toLp

end Approximation

end Window.Brownian
