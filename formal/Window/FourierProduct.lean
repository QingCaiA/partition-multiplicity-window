import Window.FourierData

/-! Exact finite products and their limits for every deterministic row cutoff.
No infinite product formula for the partition generating function is assumed. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
namespace Window.Fourier
open Window.UnitModel Window.Local

variable {n : ℕ}

def wave (v : ℝ) : ℂ := Complex.exp ((v:ℂ)*Complex.I)

@[simp] theorem wave_norm (v : ℝ) : ‖wave v‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I v

theorem wave_add (v w : ℝ) : wave (v+w) = wave v * wave w := by
  simp [wave, add_mul, Complex.exp_add]

@[fun_prop] theorem wave_continuous : Continuous wave := by unfold wave; fun_prop

private theorem prod_integral {f g : (ℕ → ℝ) → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hi : IndepFun f g μ) :
    (∫ ω, f ω * g ω ∂μ) = (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ := by
  have hm := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hi
  have he := integral_map (μ := μ) (hf.prodMk hg).aemeasurable
    (f := fun z : ℂ × ℂ => z.1*z.2) (measurable_fst.mul measurable_snd).aestronglyMeasurable
  rw [hm] at he
  have h1 : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map _ _
  have h2 : IsFiniteMeasure (μ.map g) := Measure.isFiniteMeasure_map _ _
  refine he.symm.trans ?_
  rw [integral_prod_mul (fun x : ℂ => x) (fun y : ℂ => y),
    integral_map (f := fun x : ℂ => x) hf.aemeasurable measurable_id.aestronglyMeasurable,
    integral_map (f := fun x : ℂ => x) hg.aemeasurable measurable_id.aestronglyMeasurable]

theorem indep_product (f : ℕ → (ℕ → ℝ) → ℂ)
    (hf : ∀ j, Measurable (f j)) (hi : iIndepFun f μ) (s : Finset ℕ) :
    (∫ ω, ∏ j ∈ s, f j ω ∂μ) = ∏ j ∈ s, ∫ ω, f j ω ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hind : IndepFun (fun ω => ∏ j ∈ s, f j ω) (f i) μ := by
      have h := hi.indepFun_finset_prod_of_not_mem hf his
      have e : (∏ j ∈ s, f j) = fun ω => ∏ j ∈ s, f j ω := by ext; simp [Finset.prod_apply]
      rwa [e] at h
    simp_rw [Finset.prod_insert his]
    rw [prod_integral (hf i) (Finset.measurable_prod _ fun j _ => hf j) hind.symm, ih]

def rowWave (θ : ℝ) (j m : ℕ) : ℂ := wave (θ * (((j:ℝ)+1)*m))

theorem row_integral (hn : 0 < n) (θ : ℝ) (j : ℕ) :
    (∫ ω, rowWave θ j (rows E n j ω) ∂μ) = factor (Model.t n) θ j := by
  let f := rows E n j
  have hm : Measurable f := Conditioning.row_measurable unit_rows.scaled _ _
  have hi : Integrable (rowWave θ j) (μ.map f) := by
    apply (integrable_const (μ := μ.map f) (1:ℝ)).mono'
      (measurable_of_countable _).aestronglyMeasurable
    exact Eventually.of_forall fun m => (wave_norm _).le
  let r := Extremes.q (Model.t n) j
  let z := wave (θ * ((j:ℝ)+1))
  have hr : ‖(r:ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Extremes.q_pos _ _).le,
      wave_norm, mul_one]
    exact Extremes.q_lt_one (Model.t_pos hn) _
  rw [← integral_map hm.aemeasurable hi.aestronglyMeasurable, integral_countable' hi]
  change _ = (((1-r:ℝ) : ℂ) / (1-(r:ℂ)*z))
  rw [div_eq_mul_inv, ← tsum_geometric_of_norm_lt_one hr, ← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [map_measureReal_apply hm (measurableSet_singleton m)]
  have hc : μ.real (f ⁻¹' {m}) = (1-r)*r^m := by
    rw [show μ.real (f ⁻¹' {m}) = Localization.mass (Model.t n) j m from
      (Localization.rows_of_exponentials unit_rows.scaled (Model.t_pos hn)).prob j m]
    unfold r Localization.mass Extremes.q
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have he : rowWave θ j m = z ^ m := by
    unfold rowWave z wave
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [hc, he, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow, mul_assoc]

def partialWeight (n start k : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico start k, PrefixVariance.term E n j ω

theorem finite_product (hn : 0 < n) (start k : ℕ) (θ : ℝ) :
    (∫ ω, wave (θ * partialWeight n start k ω) ∂μ) =
      ∏ j ∈ Finset.Ico start k, factor (Model.t n) θ j := by
  let f := fun j ω => rowWave θ j (rows E n j ω)
  have hf : ∀ j, Measurable (f j) := fun j =>
    (measurable_of_countable (rowWave θ j)).comp (Conditioning.row_measurable unit_rows.scaled (Model.t n) j)
  have hi : iIndepFun f μ :=
    (Conditioning.row_independent unit_rows.scaled (Model.t n)).comp (rowWave θ)
      (fun _ => measurable_of_countable _)
  have e : (fun ω => wave (θ * partialWeight n start k ω)) =
      (fun ω => ∏ j ∈ Finset.Ico start k, f j ω) := by
    funext ω
    simp only [f, partialWeight, rowWave, PrefixVariance.term, wave, Finset.mul_sum,
      Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [e, indep_product f hf hi]
  exact Finset.prod_congr rfl fun j _ => row_integral hn θ j

theorem partial_meas (n start k : ℕ) : Measurable (partialWeight n start k) := by
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_of_countable (fun m : ℕ => (m:ℝ))).comp
    (Conditioning.row_measurable unit_rows.scaled (Model.t n) i)).const_mul _

theorem partial_eventually (hn : 0 < n) (start : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, partialWeight n start k ω = weight E n start ω := by
  filter_upwards [Conditioning.finite_rows unit_rows.scaled (Model.t_pos hn)] with ω hω
  obtain ⟨m,hm⟩ := hω.bddAbove
  filter_upwards [eventually_gt_atTop m] with k hk
  unfold weight
  rw [tsum_eq_sum (s := Finset.Ico start k)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [if_neg (not_lt.mpr (Finset.mem_Ico.mp hi).1), Nat.cast_succ]
    rfl
  · intro i hi
    by_cases h : i < start
    · simp [h]
    have he : rows E n i ω = 0 := by
      by_contra hh
      exact hi (Finset.mem_Ico.mpr ⟨le_of_not_gt h, (hm hh).trans_lt hk⟩)
    simp [he]

theorem product_limit (hn : 0 < n) (start : ℕ) (θ : ℝ) :
    Tendsto (fun k => ∏ j ∈ Finset.Ico start k, factor (Model.t n) θ j)
      atTop (𝓝 (cf n start θ)) := by
  simp_rw [← finite_product hn start _ θ]
  unfold cf
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun k => (wave_continuous.measurable.comp
      ((partial_meas n start k).const_mul θ)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun k => Eventually.of_forall fun ω => (wave_norm _).le
  filter_upwards [partial_eventually hn start] with ω hw
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hw] with k hk
  rw [hk]
  rfl

theorem prefix_bound (hn : 0 < n) :
    ∀ᵐ ω ∂μ, ∀ start k, ‖partialWeight n start k ω‖ ≤ weight E n 0 ω := by
  filter_upwards [partial_eventually hn 0] with ω hw
  intro start k
  obtain ⟨m,hm,hm'⟩ := (hw.and (eventually_ge_atTop k)).exists
  rw [← hm, Real.norm_of_nonneg]
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico (Nat.zero_le _) hm') (fun i _ _ => by unfold PrefixVariance.term; positivity)
  · exact Finset.sum_nonneg fun i _ => by unfold PrefixVariance.term; positivity

theorem weight_integrable (hn : 0 < n) (start : ℕ) : Integrable (weight E n start) μ := by
  have h : Integrable (weight E n 0) μ := Assembly.weight_integrable unit_rows hn
  have e : ∀ᵐ ω ∂μ, Tendsto (fun k => partialWeight n start k ω) atTop (𝓝 (weight E n start ω)) :=
    (partial_eventually hn start).mono fun _ he => tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
  refine h.mono' (aestronglyMeasurable_of_tendsto_ae _ (fun k =>
    (partial_meas n start k).aestronglyMeasurable) e) ?_
  filter_upwards [partial_eventually hn start, prefix_bound hn] with ω hw hb
  obtain ⟨k,hk⟩ := hw.exists
  rw [← hk]
  exact hb start k

theorem mean_sum (hn : 0 < n) (start : ℕ) :
    Tendsto (fun k => ∑ j ∈ Finset.Ico start k, GeometricMean.summand (Model.t n) j)
      atTop (𝓝 (mean n start)) := by
  have he (k : ℕ) :
      (∫ ω, partialWeight n start k ω ∂μ) =
      ∑ j ∈ Finset.Ico start k, GeometricMean.summand (Model.t n) j := by
    unfold partialWeight
    rw [integral_finset_sum _ (fun j _ =>
      (PrefixVariance.term_L2 unit_rows hn j).integrable one_le_two)]
    exact Finset.sum_congr rfl fun j _ => PrefixVariance.term_mean unit_rows hn j
  simp_rw [← he]
  unfold mean
  apply tendsto_integral_of_dominated_convergence (weight E n 0)
  · exact fun k => (partial_meas n start k).aestronglyMeasurable
  · exact Assembly.weight_integrable unit_rows hn
  · exact fun k => (prefix_bound hn).mono fun _ hw => hw start k
  filter_upwards [partial_eventually hn start] with ω hw
  exact tendsto_const_nhds.congr' (hw.mono fun _ h => h.symm)

end Window.Fourier
