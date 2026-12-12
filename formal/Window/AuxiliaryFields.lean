import Window.TheoremOne

/-!
# The two auxiliary entire-process limits

Both fields on the same countable product of independent exponentials are
lifted to measurable random elements of the entire function space. Tightness
follows from the prefix estimate and equation (4), uniformly past a single
finite cutoff. The Fourier limits on the real axis identify both limiting
laws with that of the constructed Brownian integral.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Window.Derivatives BoundedContinuousFunction
namespace Window.AuxiliaryFields
open Window.Derivatives Window.Estimates Window.Model Window.UnitModel Window.Fourier

abbrev Sample := ℕ → ℝ

/-- The independent centered modes, with the sign chosen for the second
component of the difference field in `ErrorField`. -/
def Pfield (n : ℕ) (ω : Sample) : Entire :=
  ErrorField.fn n (0, fun j => -((Real.sqrt (E j ω) - Real.sqrt Real.pi / 2 : ℝ) : ℂ))

/-- The centered geometric field from the first J rows. At n = 0 the
normalization is zero, so the field is the zero function. -/
def Ffield (n : ℕ) (ω : Sample) : Entire :=
  if n = 0 then ErrorField.fn 0 (0,0)
  else ErrorField.fn n ((ErrorField.coeff μ E n ω).1,0)

theorem Pfield_eval (n : ℕ) (ω : Sample) (z : ℂ) :
    (Pfield n ω).val z = Estimates.P E n ω z := by
  change ErrorField.eval n (0, fun j => -((Real.sqrt (E j ω) - Real.sqrt Real.pi / 2 : ℝ) : ℂ)) z = _
  simp only [ErrorField.eval, Estimates.P, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, mul_zero, zero_sub, mul_neg, Finset.sum_neg_distrib, neg_neg]

theorem Ffield_eval (n : ℕ) (ω : Sample) (z : ℂ) :
    (Ffield n ω).val z = Estimates.F μ E n ω z := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [Ffield, ErrorField.fn, ErrorField.eval, Estimates.F, Model.t]
  have he := ErrorField.field_eval unit_rows hn ω z
  rw [Ffield, if_neg hn.ne']
  have hf : (ErrorField.fn n ((ErrorField.coeff μ E n ω).1,0)).val z =
      (ErrorField.fn n (ErrorField.coeff μ E n ω)).val z + Estimates.P E n ω z := by
    simp [ErrorField.fn, ErrorField.eval, ErrorField.coeff, Estimates.P]
  rw [hf, he, sub_add_cancel]

theorem Pfield_meas (n : ℕ) : Measurable (Pfield n) := by
  apply (ErrorField.fn_cont n).measurable.comp
  refine Measurable.prodMk measurable_const (measurable_pi_lambda _ fun j => ?_)
  exact (Complex.continuous_ofReal.measurable.comp
    ((unit_rows.meas j).sqrt.sub_const _)).neg

theorem Ffield_meas (n : ℕ) : Measurable (Ffield n) := by
  unfold Ffield
  by_cases hn : n = 0
  · simp only [if_pos hn]; exact measurable_const
  simp only [if_neg hn]
  have hg := Localization.rows_of_exponentials unit_rows.scaled (t_pos (Nat.pos_of_ne_zero hn))
  apply (ErrorField.fn_cont n).measurable.comp
  refine Measurable.prodMk (measurable_pi_lambda _ fun m => ?_) measurable_const
  exact (measurable_const.indicator (Occupancy.hit_meas hg _ m)).sub measurable_const

theorem Pfield_real (n : ℕ) (ω : Sample) (x : ℝ) :
    ((Pfield n ω).val (x : ℂ)).im = 0 := by
  have he : Estimates.P E n ω (x:ℂ) =
      ((1 / Real.sqrt (H n) * ∑ j ∈ Finset.range ⌊1 / eps n⌋₊,
        Real.exp (x * (1 - Real.log ((j:ℝ)+1) / H n)) / Real.sqrt ((j:ℝ)+1) *
          (Real.sqrt (E j ω) - Real.sqrt Real.pi / 2) : ℝ) : ℂ) := by
    simp only [Estimates.P,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_exp]
  rw [Pfield_eval,he,Complex.ofReal_im]

theorem Ffield_real (n : ℕ) (ω : Sample) (x : ℝ) :
    ((Ffield n ω).val (x : ℂ)).im = 0 := by
  rw [Ffield_eval]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [Estimates.F,Model.t]
  have he : exponent n (x:ℂ) = ((1/2 + x/H n : ℝ) : ℂ) := by
    unfold exponent
    push_cast
    rfl
  have hp (m : ℕ) : ((m:ℂ) ^ exponent n (x:ℂ)).im = 0 := by
    rw [he,← Complex.ofReal_natCast,← Complex.ofReal_cpow (Nat.cast_nonneg _),Complex.ofReal_im]
  have hs (w : Sample) : (distinctSum n E (x:ℂ) w).im = 0 := by
    rw [distinctSum,Complex.im_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    split
    · exact hp m
    · rfl
  have hi := (Occupancy.distinctSum_L2 unit_rows hn (x:ℂ)).integrable one_le_two
  have ht : (∫ w, distinctSum n E (x:ℂ) w ∂μ).im = 0 := by
    rw [← show (∫ w, (distinctSum n E (x:ℂ) w).im ∂μ) =
      (∫ w, distinctSum n E (x:ℂ) w ∂μ).im from integral_im hi]
    simp only [hs, integral_zero]
  simp only [Estimates.F,Complex.im_ofReal_mul,Complex.sub_im,hs,ht,sub_zero,mul_zero]

/-- The bounds apply after a single cutoff independent of the circle radius. -/
def MomentControl (Q : ℕ → Sample → Entire) : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, ∀ n, 2 ≤ n → 1 ≤ H n → ∀ z : ℂ, ‖z‖ ≤ R →
    Integrable (fun ω => ‖(Q n ω).val z‖^2) μ ∧
    (∫ ω, ‖(Q n ω).val z‖^2 ∂μ) ≤ C

theorem Ffield_moments : MomentControl Ffield := by
  intro R
  refine ⟨10 * Real.exp (8*R),fun n hn hh z hz => ?_⟩
  simp_rw [Ffield_eval]
  exact (Occupancy.prefix_bound unit_rows (by omega : 0 < n) hh hz).2

theorem Pfield_moments : MomentControl Pfield := by
  intro R
  refine ⟨2 * (10 * Real.exp (8*R) + Approx.bound R),fun n hn hh z hz => ?_⟩
  simp_rw [Pfield_eval]
  obtain ⟨_,hF,hFb⟩ := Occupancy.prefix_bound unit_rows (by omega : 0 < n) hh hz
  obtain ⟨hD,hDb⟩ := Approx.pointwise unit_rows hn hh hz
  let B := fun ω => 2 * (‖F μ E n ω z‖^2 + ‖F μ E n ω z - P E n ω z‖^2)
  have hi : Integrable B μ := (hF.add hD).const_mul _
  have hb (ω : Sample) : ‖P E n ω z‖^2 ≤ B ω := by
    unfold B
    have hl := norm_sub_le (F μ E n ω z) (F μ E n ω z - P E n ω z)
    rw [sub_sub_cancel] at hl
    refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans ?_
    nlinarith [sq_nonneg (‖F μ E n ω z‖ - ‖F μ E n ω z - P E n ω z‖)]
  have hP : Integrable (fun ω => ‖P E n ω z‖^2) μ :=
    hi.mono' ((Samples.P_meas n z).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hb ω))
  refine ⟨hP, (integral_mono hP hi hb).trans ?_⟩
  unfold B
  rw [integral_const_mul,integral_add hF hD]
  exact mul_le_mul_of_nonneg_left (add_le_add hFb
    (hDb.trans (div_le_self (Approx.bound_pos R).le hh))) (by norm_num)

variable {Q : ℕ → Sample → Entire}

def law (Q : ℕ → Sample → Entire) (hm : ∀ n, Measurable (Q n))
    (n : ℕ) : ProbabilityMeasure Entire :=
  ⟨μ.map (Q n), isProbabilityMeasure_map (hm n).aemeasurable⟩

def limitLaw : ProbabilityMeasure Entire :=
  ⟨Schauder.law.map limitProcess, isProbabilityMeasure_map integral_model.2.1.aemeasurable⟩

def TestLimit (Q : ℕ → Sample → Entire) : Prop :=
  ∀ {d : ℕ} (x c : Fin d → ℝ),
    Tendsto (fun n => ∫ ω, wave (∑ i, c i * realTrace (Q n ω) (x i)) ∂μ) atTop
      (𝓝 (∫ ω, wave (∑ i, c i * realTrace (limitProcess ω) (x i)) ∂Schauder.law))

theorem Pfield_tests : TestLimit Pfield := by
  intro d x c
  simp_rw [realTrace, Pfield_eval]
  exact LimitGaussian.modes_to_integral integral_model x c

theorem Ffield_tests : TestLimit Ffield := by
  intro d x c
  simp_rw [realTrace, Ffield_eval]
  exact (LimitGaussian.modes_to_integral integral_model x c).congr_dist
    (Samples.mode_error x c real_approximation)

/-- Ignoring any fixed number of initial laws leaves the weak limit unchanged.
Here the cutoff is independent of the radius in the tightness argument. -/
theorem tight_tail (hm : ∀ n, Measurable (Q n)) (hs : MomentControl Q) :
    ∃ N : ℕ, IsTightMeasureSet
      (Cylinders.laws (fun n : ℕ => law Q hm (n+N)) limitLaw) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2:ℕ)).and (Kernel.tendsto_H.eventually (eventually_ge_atTop (1:ℝ))))
  refine ⟨N, (Upgrade.tight_singleton limitLaw.toMeasure).union ?_⟩
  apply Montel.tight_of_second_moments
  · rintro _ ⟨n,rfl⟩
    infer_instance
  intro m
  obtain ⟨C,hC⟩ := hs (m+1)
  refine ⟨C,?_⟩
  rintro _ ⟨n,rfl⟩ z hz
  have hn := hN (n+N) (Nat.le_add_left N n)
  have hz' : ‖z‖ ≤ (m:ℝ)+1 := by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact hz.le
  obtain ⟨hi,hb⟩ := hC (n+N) hn.1 hn.2 z hz'
  have hcont : Continuous (fun f : Entire => ‖f.val z‖^2) :=
    ((continuous_eval_const z).comp continuous_subtype_val).norm.pow 2
  have he := (hm (n+N)).aemeasurable (μ := μ)
  exact ⟨(integrable_map_measure hcont.aestronglyMeasurable he).mpr hi,
    (integral_map he hcont.aestronglyMeasurable).trans_le hb⟩

open Window.PartitionTests Window.Characteristic

variable {d : ℕ}

private def projected (x : Fin d → ℝ) (P : ProbabilityMeasure Entire) : Law d :=
  ⟨P.toMeasure.map (evaluation x),
    isProbabilityMeasure_map (evaluation x).continuous.measurable.aemeasurable⟩

private theorem projected_integral {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (x : Fin d → ℝ) (P : ProbabilityMeasure Entire) {f : Vec d → B} (hf : Continuous f) :
    (∫ y, f y ∂(projected x P).toMeasure) =
    ∫ z, f (evaluation x z) ∂P.toMeasure :=
  integral_map (evaluation x).continuous.measurable.aemeasurable hf.aestronglyMeasurable

private theorem weak_points (hm : ∀ n, Measurable (Q n)) (hc : TestLimit Q) (N : ℕ)
    (ht : IsTightMeasureSet (Cylinders.laws (fun n => law Q hm (n+N)) limitLaw))
    (x : Fin d → ℝ) :
    Tendsto (fun n => projected x (law Q hm (n+N))) atTop
      (𝓝 (projected x limitLaw)) := by
  apply Characteristic.weak_of_tight
  · refine (ht.map (evaluation x).continuous).subset ?_
    rintro _ (rfl | ⟨n,rfl⟩)
    · exact ⟨limitLaw.toMeasure, Or.inl rfl, rfl⟩
    · exact ⟨(law Q hm (n+N)).toMeasure, Or.inr ⟨n,rfl⟩, rfl⟩
  intro c
  have hf := (chi_continuous c).comp (evaluation x).continuous
  rw [projected_integral x limitLaw (chi_continuous c)]
  have he := integral_map (f := fun z => chi c (evaluation x z))
    (μ := Schauder.law) integral_model.2.1.aemeasurable hf.aestronglyMeasurable
  rw [show limitLaw.toMeasure = Schauder.law.map limitProcess from rfl, he]
  refine ((hc x c).comp (tendsto_add_atTop_nat N)).congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [projected_integral x (law Q hm (n+N)) (chi_continuous c)]
  exact (integral_map (μ := μ) (f := fun z => chi c (evaluation x z))
    (hm (n+N)).aemeasurable hf.aestronglyMeasurable).symm

private theorem weak_samples (hm : ∀ n, Measurable (Q n)) (hc : TestLimit Q)
    (hr : ∀ n ω (x:ℝ), ((Q n ω).val (x:ℂ)).im = 0) (N : ℕ)
    (ht : IsTightMeasureSet (Cylinders.laws (fun n => law Q hm (n+N)) limitLaw)) :
    Cylinders.sampleConvergence (fun n => law Q hm (n+N)) limitLaw atTop := by
  intro d ψ
  let x := fun i : Fin d => Cylinders.site i.val
  let lift : C(Fin d → ℝ, Fin d → ℂ) :=
    ⟨fun v i => (v i : ℂ), continuous_pi fun i =>
      Complex.continuous_ofReal.comp (continuous_apply i)⟩
  have he (f : Entire) (hf : ∀ y : ℝ, (f.val y).im = 0) :
      lift (evaluation x f) = Cylinders.samples d f := by
    funext i
    change ((f.val (x i:ℂ)).re : ℂ) = f.val (x i:ℂ)
    simpa only [hf, Complex.ofReal_zero, zero_mul, add_zero] using
      Complex.re_add_im (f.val (x i:ℂ))
  let φ := ψ.compContinuous lift
  have eqn (P : ProbabilityMeasure Entire)
      (hp : ∀ᵐ f ∂P.toMeasure, ∀ y : ℝ, (f.val y).im = 0) :
      (∫ v, φ v ∂(projected x P).toMeasure) =
        ∫ f, ψ (Cylinders.samples d f) ∂P.toMeasure := by
    rw [projected_integral x P φ.continuous]
    exact integral_congr_ae (hp.mono fun f hf => congrArg ψ (he f hf))
  have hreal : MeasurableSet {f : Entire | ∀ y : ℝ, (f.val y).im = 0} := by
    simp only [setOf_forall]
    exact (isClosed_iInter fun y => isClosed_eq
      (Complex.continuous_im.comp ((continuous_eval_const _).comp continuous_subtype_val))
      continuous_const).measurableSet
  have hl : ∀ᵐ f ∂limitLaw.toMeasure, ∀ y : ℝ, (f.val y).im = 0 :=
    (ae_map_iff integral_model.2.1.aemeasurable hreal).mpr integral_model.2.2.1
  have hq (n : ℕ) : ∀ᵐ f ∂(law Q hm n).toMeasure, ∀ y : ℝ, (f.val y).im = 0 :=
    (ae_map_iff (hm n).aemeasurable hreal).mpr (Eventually.of_forall (hr n))
  have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (weak_points hm hc N ht x) φ
  rw [eqn limitLaw hl] at hw
  exact hw.congr' (Eventually.of_forall fun n => eqn _ (hq (n+N)))

/-- A common analytic-process argument for both lifts. -/
theorem weak_criterion (hm : ∀ n, Measurable (Q n)) (hs : MomentControl Q)
    (hc : TestLimit Q) (hr : ∀ n ω (x : ℝ), ((Q n ω).val (x:ℂ)).im = 0) :
    Tendsto (law Q hm) atTop (𝓝 limitLaw) := by
  obtain ⟨N,hN⟩ := tight_tail hm hs
  exact (tendsto_add_atTop_iff_nat N).mp
    (Cylinders.weak_of_tight_of_samples hN (weak_samples hm hc hr N hN))

/-- Weak convergence of the independent mode field on the space of
entire functions, with uniform convergence on compact subsets. -/
theorem P_weak : Tendsto (law Pfield Pfield_meas) atTop (𝓝 limitLaw) :=
  weak_criterion Pfield_meas Pfield_moments Pfield_tests Pfield_real

/-- Weak convergence of the centered geometric field on the same space. -/
theorem F_weak : Tendsto (law Ffield Ffield_meas) atTop (𝓝 limitLaw) :=
  weak_criterion Ffield_meas Ffield_moments Ffield_tests Ffield_real

/-- The two limits as expectations under the concrete source and target
probability measures, for any bounded continuous functional. -/
theorem common_limit (φ : Entire →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, φ (Pfield n ω) ∂UnitModel.μ) atTop
      (𝓝 (∫ ω, φ (limitProcess ω) ∂Schauder.law)) ∧
    Tendsto (fun n => ∫ ω, φ (Ffield n ω) ∂UnitModel.μ) atTop
      (𝓝 (∫ ω, φ (limitProcess ω) ∂Schauder.law)) := by
  have h (Q : ℕ → Sample → Entire) (hm : ∀ n, Measurable (Q n))
      (hw : Tendsto (law Q hm) atTop (𝓝 limitLaw)) :
      Tendsto (fun n => ∫ ω, φ (Q n ω) ∂UnitModel.μ) atTop
        (𝓝 (∫ ω, φ (limitProcess ω) ∂Schauder.law)) := by
    have hφ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw φ
    have hc := φ.continuous.measurable
    rw [← integral_map integral_model.2.1.aemeasurable hc.aestronglyMeasurable]
    exact hφ.congr' (Eventually.of_forall fun n =>
      integral_map (hm n).aemeasurable hc.aestronglyMeasurable)
  exact ⟨h _ _ P_weak,h _ _ F_weak⟩

end Window.AuxiliaryFields
