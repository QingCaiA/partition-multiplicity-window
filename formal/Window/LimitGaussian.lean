import Window.Modes
import Window.Covariance

/-!
# Characteristic functions of the limiting Brownian projections

The finite sums are linear combinations of evaluations at mesh times. We pass
to the limit in L² for their second moments, and along an almost surely
convergent subsequence for their bounded complex exponentials.
-/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace Window.Derivatives

namespace Window.LimitGaussian
open Window.Derivatives Window.Targets Window.Fourier

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Ω → C(ℝ,ℝ)} {G : Ω → Entire} {d : ℕ}

private theorem normal_cf {f : Ω → ℝ} {v : ℝ} (h : centeredNormal μ f v) :
    (∫ ω, wave (f ω) ∂μ) = Complex.exp (((-(∫ ω, f ω ^ 2 ∂μ) / 2 : ℝ) : ℂ)) := by
  rw [(Gaussian.normal_second h).2]
  obtain ⟨hm,a,rfl,he⟩ := h
  rw [← integral_map hm.aemeasurable wave_continuous.measurable.aestronglyMeasurable, he]
  have hc := charFun_gaussianReal (μ := 0) (v := a) 1
  rw [charFun_apply_real] at hc
  simpa [wave,neg_div] using hc

private theorem mesh_in {N i : ℕ} (hi : i ≤ N) : mesh N i ∈ Icc (0:ℝ) 1 := by
  unfold mesh
  rcases Nat.eq_zero_or_pos N with h|h
  · simp [h]; norm_num
  constructor
  · positivity
  · have hb : (i:ℝ) / (2*N) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show (i:ℝ) ≤ N by exact_mod_cast hi]
    linarith

private theorem real_step (N : ℕ) (w : C(ℝ,ℝ)) (x : ℝ) :
    (brownSum N w x).re = Real.sqrt (1-Real.pi/4) *
      ∑ j : Fin N, Real.exp (x * mesh N j.val) *
        (w (mesh N (j.val+1)) - w (mesh N j.val)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.exp (x * mesh N j) *
        (w (mesh N (j+1)) - w (mesh N j)))]
  conv_rhs => rw [← Complex.ofReal_re (Real.sqrt (1-Real.pi/4) *
    ∑ j ∈ Finset.range N, Real.exp (x * mesh N j) *
      (w (mesh N (j+1)) - w (mesh N j)))]
  simp only [brownSum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_exp]

omit [IsProbabilityMeasure μ] in
private theorem normal_linear (hW : Brownian μ W) {ι : Type} [Fintype ι]
    (w c : ι → ℝ) (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) :
    ∃ v, centeredNormal μ (fun ω => ∑ i, c i * W ω (w i)) v := by
  let e := (Fintype.equivFin ι).symm
  have h := hW.2.2 _ (w ∘ e) (c ∘ e) (fun i => hw (e i))
  have he (ω : Ω) : (∑ i, (c ∘ e) i * W ω ((w ∘ e) i)) =
      ∑ i, c i * W ω (w i) := e.sum_comp (fun i => c i * W ω (w i))
  simp_rw [he] at h
  exact ⟨_,h⟩

omit [IsProbabilityMeasure μ] in
private theorem normal_projection (hW : Brownian μ W) (N : ℕ) (x c : Fin d → ℝ) :
    ∃ v, centeredNormal μ (fun ω => ∑ i, c i * (brownSum N (W ω) (x i)).re) v := by
  let time := fun p : Fin d × Fin N × Bool =>
    mesh N (if p.2.2 then p.2.1.val + 1 else p.2.1.val)
  let coeff := fun p : Fin d × Fin N × Bool =>
    (if p.2.2 then (1:ℝ) else -1) * c p.1 * Real.sqrt (1-Real.pi/4) *
      Real.exp (x p.1 * mesh N p.2.1.val)
  have ht (p) : time p ∈ Icc (0:ℝ) 1 := by
    apply mesh_in
    split
    · exact p.2.1.isLt
    · exact p.2.1.isLt.le
  have h := normal_linear hW time coeff ht
  have he (ω : Ω) : (∑ i, c i * (brownSum N (W ω) (x i)).re) =
      ∑ p, coeff p * W ω (time p) := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,real_step,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [coeff,time,Bool.false_eq_true,if_true,if_false]
    ring
  simp_rw [he]
  exact h

omit [IsProbabilityMeasure μ] in
private theorem sum_coe (Y : Fin d → Lp ℝ 2 μ) (Z : Fin d → Ω → ℝ)
    (h : ∀ i, (Y i : Ω → ℝ) =ᵐ[μ] Z i) (c : Fin d → ℝ) (s : Finset (Fin d)) :
    (↑(∑ i ∈ s, c i • Y i) : Ω → ℝ) =ᵐ[μ] fun ω => ∑ i ∈ s, c i * Z i ω := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    filter_upwards [Lp.coeFn_add (c i • Y i) (∑ j ∈ s, c j • Y j), Lp.coeFn_smul (c i) (Y i),
      h i,ih] with ω ha hb hc hd
    rw [ha,Pi.add_apply,hb,Pi.smul_apply,hc,hd,smul_eq_mul]

omit [IsProbabilityMeasure μ] in
private theorem inner_rep {u v : Lp ℝ 2 μ} {A B : Ω → ℝ}
    (ha : (u : Ω → ℝ) =ᵐ[μ] A) (hb : (v : Ω → ℝ) =ᵐ[μ] B) :
    ⟪u,v⟫_ℝ = ∫ ω, A ω * B ω ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha,hb] with ω h₁ h₂
  simp only [h₁,h₂,RCLike.inner_apply,starRingEnd_apply,star_trivial,mul_comm]

private theorem normal_L2_limit {U : ℕ → Lp ℝ 2 μ} {V : Lp ℝ 2 μ}
    {F : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hU : ∀ n, (U n : Ω → ℝ) =ᵐ[μ] F n) (hV : (V : Ω → ℝ) =ᵐ[μ] Y)
    (ht : Tendsto U atTop (𝓝 V))
    (hg : ∀ n, ∃ v, centeredNormal μ (F n) v) :
    (∫ ω, wave (Y ω) ∂μ) = Complex.exp (((-⟪V,V⟫_ℝ / 2 : ℝ) : ℂ)) := by
  obtain ⟨ns,hns,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hL : Tendsto (fun j => ∫ ω, wave (F (ns j) ω) ∂μ) atTop
      (𝓝 (∫ ω, wave (Y ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_
      (integrable_const _) (fun j => Eventually.of_forall fun _ => (wave_norm _).le) ?_
    · intro j
      obtain ⟨v,h⟩ := hg (ns j)
      exact (wave_continuous.measurable.comp h.1).aestronglyMeasurable
    · filter_upwards [ha,hV,ae_all_iff.mpr hU] with ω h₁ h₂ h₃
      have h : Tendsto (fun j => F (ns j) ω) atTop (𝓝 (Y ω)) := by
        rw [← h₂]
        exact h₁.congr (fun j => h₃ (ns j))
      exact (wave_continuous.tendsto _).comp h
  have hr := (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp
    (((ht.inner (𝕜 := ℝ) ht).neg.div_const 2).comp hns.tendsto_atTop))
  refine tendsto_nhds_unique hL (hr.congr ?_)
  intro j
  obtain ⟨v,h⟩ := hg (ns j)
  simp only [Function.comp_apply,inner_rep (hU (ns j)) (hU (ns j)), ← sq]
  exact (normal_cf h).symm

/-- Finite-dimensional characteristic functions of any entire version of
the specified Brownian integral, at arbitrary real evaluation sites. -/
theorem characteristic (hG : IntegralVersion μ W G) (x c : Fin d → ℝ) :
    (∫ ω, wave (∑ i, c i * realTrace (G ω) (x i)) ∂μ) =
      Complex.exp (((-(∑ i, ∑ j, c i * c j * Kernel.covariance (x i) (x j)) / 2 : ℝ) : ℂ)) := by
  have hi := fun (N : ℕ) (hN : 0 < N) (a : ℝ) =>
    BrownianSteps.integrable_sq (Gaussian.brownian_product hG.1) a hN
  let U := fun N i => (Window.Brownian.brownSum_memLp hG hi N (x i)).toLp _
  let V := fun i => (Window.Brownian.realTrace_memLp hG (x i)).toLp _
  have hu (N i) : (U N i : Ω → ℝ) =ᵐ[μ] fun ω => (brownSum N (W ω) (x i)).re :=
    (Window.Brownian.brownSum_memLp hG hi N (x i)).coeFn_toLp
  have hv (i) : (V i : Ω → ℝ) =ᵐ[μ] fun ω => realTrace (G ω) (x i) :=
    (Window.Brownian.realTrace_memLp hG (x i)).coeFn_toLp
  have hlim : Tendsto (fun N => ∑ i, c i • U N i) atTop (𝓝 (∑ i, c i • V i)) := by
    apply tendsto_finset_sum
    exact fun i _ => (Window.Brownian.brownSum_L2 hG hi (x i)).const_smul (c i)
  have he := normal_L2_limit
    (fun N => sum_coe (U N) _ (hu N) c Finset.univ) (sum_coe V _ hv c Finset.univ)
    hlim (fun N => normal_projection hG.1 N x c)
  have hcov (i j) : ⟪V i,V j⟫_ℝ = Kernel.covariance (x i) (x j) := by
    rw [inner_rep (hv i) (hv j)]
    have h := (Window.derivative_covariance Ω μ W G hG (x i) (x j) 0 0).2
    simpa only [iteratedDeriv_zero,Nat.zero_add,Kernel.covariance,Kernel.moment] using h
  rw [he]
  congr 4
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,hcov,mul_assoc]

/-- The real projection limit for P, identified directly with that of G. -/
theorem modes_to_integral (hG : IntegralVersion μ W G) (x c : Fin d → ℝ) :
    Tendsto (fun n => ∫ ω, wave (∑ i, c i * (Estimates.P UnitModel.E n ω (x i : ℂ)).re)
      ∂UnitModel.μ) atTop (𝓝 (∫ ω, wave (∑ i, c i * realTrace (G ω) (x i)) ∂μ)) := by
  rw [characteristic hG]
  exact Modes.characteristic_limit x c

end Window.LimitGaussian
