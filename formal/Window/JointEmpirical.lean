import Window.JointPhase

/-!
# Empirical laws and their finite Fourier tests

Each source law is the uniform measure on the finite type of partitions,
pushed forward by the actual triple of observables. Real weak convergence
also controls bounded complex tests by taking their two components.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Window.Derivatives BoundedContinuousFunction
namespace Window.Joint
open Window.Model Window.Derivatives Window.Targets Window.Fourier Window.JointCriterion

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
variable {D : Type} [MeasurableSpace D]

def empirical (n : ℕ) (X : Nat.Partition n → D) : ProbabilityMeasure D :=
  ⟨(Fintype.card (Nat.Partition n) : ℝ≥0∞)⁻¹ •
    ∑ q : Nat.Partition n, Measure.dirac (X q), ⟨by
    rw [Measure.smul_apply,Measure.finset_sum_apply,smul_eq_mul]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ,nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (Fintype.card_pos (α := Nat.Partition n)).ne')
      (ENNReal.natCast_ne_top _)⟩⟩

theorem empirical_real [MeasurableSingletonClass D] (n : ℕ) (X : Nat.Partition n → D) (f : D → ℝ) :
    (∫ y, f y ∂(empirical n X).toMeasure) =
      (∑ q, f (X q)) / Fintype.card (Nat.Partition n) := by
  unfold empirical
  simp only [ProbabilityMeasure.toMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, integral_finset_sum_measure (fun _ _ => integrable_dirac),
    integral_dirac, div_eq_inv_mul]

theorem empirical_complex [MeasurableSingletonClass D] (n : ℕ) (X : Nat.Partition n → D) (f : D → ℂ) :
    (∫ y, f y ∂(empirical n X).toMeasure) = avg n (fun q => f (X q)) := by
  unfold empirical avg
  simp only [ProbabilityMeasure.toMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul,
    integral_finset_sum_measure (fun _ _ => integrable_dirac), integral_dirac,
    Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def imageLaw (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → D} (hm : Measurable Y) :
    ProbabilityMeasure D := ⟨μ.map Y,isProbabilityMeasure_map hm.aemeasurable⟩

omit [MeasurableSpace D] in
theorem weak_complex [TopologicalSpace D] {X : (n : ℕ) → Nat.Partition n → D}
    {Y : Ω → D} (hw : Weak X μ Y) (g : D → ℂ)
    (hc : Continuous g) (hm : Measurable (g ∘ Y)) (hb : ∀ y, ‖g y‖ = 1) :
    Tendsto (fun n => avg n (fun q => g (X n q))) atTop (𝓝 (∫ ω, g (Y ω) ∂μ)) := by
  let gr := BoundedContinuousFunction.mkOfBound
    (⟨fun y => (g y).re, Complex.continuous_re.comp hc⟩ : C(D,ℝ)) 2
    (fun x y => (dist_le_norm_add_norm _ _).trans (by
      change ‖(g x).re‖ + ‖(g y).re‖ ≤ 2
      rw [Real.norm_eq_abs,Real.norm_eq_abs]
      linarith [Complex.abs_re_le_norm (g x),Complex.abs_re_le_norm (g y),hb x,hb y]))
  let gi := BoundedContinuousFunction.mkOfBound
    (⟨fun y => (g y).im, Complex.continuous_im.comp hc⟩ : C(D,ℝ)) 2
    (fun x y => (dist_le_norm_add_norm _ _).trans (by
      change ‖(g x).im‖ + ‖(g y).im‖ ≤ 2
      rw [Real.norm_eq_abs,Real.norm_eq_abs]
      linarith [Complex.abs_im_le_norm (g x),Complex.abs_im_le_norm (g y),hb x,hb y]))
  have hgi : Integrable (fun ω => g (Y ω)) μ :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω => (hb (Y ω)).le)
  have hr : (∫ ω, gr (Y ω) ∂μ) = (∫ ω, g (Y ω) ∂μ).re := integral_re hgi
  have hi : (∫ ω, gi (Y ω) ∂μ) = (∫ ω, g (Y ω) ∂μ).im := integral_im hgi
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hw gr)).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hw gi)).mul_const Complex.I)
  rw [hr, hi, Complex.re_add_im] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (((∑ q, (g (X n q)).re) / (Fintype.card (Nat.Partition n):ℝ) : ℝ) : ℂ) +
      (((∑ q, (g (X n q)).im) / (Fintype.card (Nat.Partition n):ℝ) : ℝ) : ℂ) *
        Complex.I = _
  rw [← Complex.re_sum, ← Complex.im_sum, Complex.ofReal_div, Complex.ofReal_div,
    Complex.ofReal_natCast, div_mul_eq_mul_div, ← add_div, Complex.re_add_im]
  rfl

def occ (f : Fin k → Vague.Test) (n : ℕ) (q : Nat.Partition n) :=
  fun i => Model.U (Vague.extendZero (f i)) q

def observe (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Fin k → Vague.Test)
    (n : ℕ) (q : Nat.Partition n) : Space p k :=
  (analyticX q, Y p q, occ f n q)

def population (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Fin k → Vague.Test)
    (n : ℕ) := empirical n (observe p f n)

variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {α : Measure A} {β : Measure B} {γ : Measure C}
  [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure γ]
  {G : A → Entire} {R : B → Vague.Seq p} {Z : C → Fin k → ℝ}

def three (G : A → Entire) (R : B → Vague.Seq p) (Z : C → Fin k → ℝ) :
    A × B × C → Space p k := fun ω => (G ω.1, R ω.2.1, Z ω.2.2)

theorem three_meas (hg : Measurable G) (hr : Measurable R) (hz : Measurable Z) :
    Measurable (three G R Z) :=
  (hg.comp measurable_fst).prodMk ((hr.comp (measurable_fst.comp measurable_snd)).prodMk
    (hz.comp (measurable_snd.comp measurable_snd)))

def jointLaw (α : Measure A) (β : Measure B) (γ : Measure C)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure γ]
    (hg : Measurable G) (hr : Measurable R) (hz : Measurable Z) : ProbabilityMeasure (Space p k) :=
  imageLaw (α.prod (β.prod γ)) (three_meas hg hr hz)

set_option maxHeartbeats 600000 in
theorem characteristic (hp : p ≠ ⊤)
    (hg : Measurable G) (hr : Measurable R) (hz : Measurable Z)
    (hreal : ∀ᵐ a ∂α, ∀ x : ℝ, ((G a).val x).im = 0)
    (hwG : Weak (fun _ q => analyticX q) α G)
    (hwR : Weak (fun _ q => Y p q) β R)
    {f : Fin k → Vague.Test} (hwZ : Weak (occ f) γ Z) (hfac : Factorization p f) :
    Converges (phases p k) (population p f) (jointLaw α β γ hg hr hz) := by
  haveI := seq_second hp
  intro θ
  obtain ⟨d,x,a,b,v,he⟩ := phase_form θ
  have hga := weak_complex hwG (gaussWave x a) (continuous_gaussWave _ _)
    ((continuous_gaussWave x a).measurable.comp hg) (fun _ => wave_norm _)
  have hra := weak_complex hwR (rankWave b) (continuous_rankWave _)
    ((continuous_rankWave b).measurable.comp hr) (fun _ => wave_norm _)
  have hza := weak_complex hwZ (occupancyWave v) (continuous_occupancyWave _)
    ((continuous_occupancyWave v).measurable.comp hz) (fun _ => wave_norm _)
  have hmain := (hfac d d x a b v).add ((hga.mul hra).mul hza)
  rw [zero_add] at hmain
  let g := fun z => wave (θ.val z)
  have hm : Measurable g := wave_continuous.measurable.comp θ.val.continuous.measurable
  have hlim : (∫ u, wave (θ.val u) ∂(jointLaw α β γ hg hr hz).toMeasure) =
      ((∫ u, gaussWave x a (G u) ∂α) * ∫ u, rankWave b (R u) ∂β) *
        ∫ u, occupancyWave v (Z u) ∂γ := by
    refine (integral_map (three_meas hg hr hz).aemeasurable hm.aestronglyMeasurable).trans ?_
    have hp₁ : MeasurePreserving Prod.fst (α.prod (β.prod γ)) α := proj₁
    rw [mul_assoc, ← integral_prod_mul, ← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards [hp₁.quasiMeasurePreserving.ae hreal] with ω hω
    exact (he (three G R Z ω) hω).trans (mul_assoc _ _ _)
  rw [hlim]
  refine hmain.congr' (Eventually.of_forall fun n => ?_)
  change avg n (fun q => analyticSignal x a q * rankSignal p b q * binSignal f v q) -
    avg n (analyticSignal x a) * avg n (rankSignal p b) * avg n (binSignal f v) +
    avg n (analyticSignal x a) * avg n (rankSignal p b) * avg n (binSignal f v) =
    (∫ y, g y ∂(empirical n (observe p f n)).toMeasure)
  rw [sub_add_cancel, empirical_complex]
  unfold avg
  exact congrArg (fun z => z / (Fintype.card (Nat.Partition n) : ℂ))
    (Finset.sum_congr rfl fun q _ => (he (observe p f n q) (Model.real_on_axis q)).symm)

end Window.Joint
