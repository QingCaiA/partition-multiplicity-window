import Window.Montel
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Weak convergence from finite-dimensional convergence and tightness

Evaluations on the real sequence 1, 1/2, 1/3, ... already determine an
entire function by the identity theorem. Clipped cylinder functions built
from these evaluations approximate every bounded continuous test on a tight
compact set, without enlarging its global bound.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal Window.Derivatives BoundedContinuousFunction

namespace Window.Cylinders
open Window.Derivatives

def site (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

/-- The first d real arguments, allowing complex values at those arguments. -/
def samples (d : ℕ) : C(Entire, Fin d → ℂ) :=
  ⟨fun f i => f.val (site i.val),
    continuous_pi fun i =>
      (continuous_eval_const (site i.val : ℂ)).comp continuous_subtype_val⟩

theorem determined {f g : Entire}
    (h : ∀ j : ℕ, f.val (site j) = g.val (site j)) : f = g := by
  have ht : Tendsto (fun j => (site j : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have h₀ : Tendsto site atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp h₀
  have hne : Tendsto (fun j => (site j : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
      (Eventually.of_forall fun j => ?_)
    have hp : 0 < site j := by unfold site; positivity
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  have han (a : Entire) : AnalyticOnNhd ℂ a.val univ :=
    fun z _ => a.property.analyticAt z
  apply Subtype.ext
  apply DFunLike.coe_injective
  exact (han f).eq_of_frequently_eq (han g) (z₀ := 0)
    (hne.frequently (Eventually.of_forall h).frequently)

private def initial {d e : ℕ} (h : d ≤ e) : C(Fin e → ℂ, Fin d → ℂ) :=
  ⟨fun v j => v (Fin.castLE h j), continuous_pi fun j => continuous_apply (Fin.castLE h j)⟩

/-- Continuous functions of finitely many samples form an algebra. -/
private def algebra : Subalgebra ℝ C(Entire, ℝ) where
  carrier := {φ | ∃ d : ℕ, ∃ g : C(Fin d → ℂ, ℝ), ∀ f, φ f = g (samples d f)}
  algebraMap_mem' c := ⟨0, ContinuousMap.const _ c, fun _ => rfl⟩
  zero_mem' := ⟨0,0,fun _ => rfl⟩
  one_mem' := ⟨0,1,fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨d,f,hf⟩ ⟨e,g,hg⟩
    refine ⟨max d e, f.comp (initial (le_max_left d e)) +
      g.comp (initial (le_max_right d e)), fun z => ?_⟩
    exact congrArg₂ (· + ·) (hf z) (hg z)
  mul_mem' := by
    rintro a b ⟨d,f,hf⟩ ⟨e,g,hg⟩
    refine ⟨max d e, f.comp (initial (le_max_left d e)) *
      g.comp (initial (le_max_right d e)), fun z => ?_⟩
    exact congrArg₂ (· * ·) (hf z) (hg z)

private theorem separates : algebra.SeparatesPoints := by
  intro f g hfg
  have hne : ∃ j : ℕ, f.val (site j) ≠ g.val (site j) := by
    by_contra! h
    exact hfg (determined h)
  obtain ⟨j,hj⟩ := hne
  let ψ : C(Fin (j+1) → ℂ, ℝ) :=
    ⟨fun v => dist (v ⟨j,Nat.lt_succ_self j⟩) (g.val (site j)),
      (continuous_apply _).dist continuous_const⟩
  let φ := ψ.comp (samples (j+1))
  refine ⟨φ, ⟨φ, ⟨j+1,ψ,fun _ => rfl⟩,rfl⟩, ?_⟩
  change dist (f.val (site j)) (g.val (site j)) ≠ dist (g.val (site j)) (g.val (site j))
  rw [dist_self]
  exact (dist_pos.mpr hj).ne'

private def clip (M x : ℝ) := max (-M) (min M x)

private theorem clip_bound {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : ‖clip M x‖ ≤ M := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_approx {M x y : ℝ} (hy : ‖y‖ ≤ M) :
    ‖clip M x - y‖ ≤ ‖x-y‖ := by
  simp only [Real.norm_eq_abs,abs_le] at hy
  simp only [clip,Real.norm_eq_abs]
  rcases le_total M x with hx|hx
  · rw [min_eq_left hx, max_eq_right (by linarith),
      abs_of_nonneg (by linarith : 0 ≤ M-y), abs_of_nonneg (by linarith : 0 ≤ x-y)]
    linarith
  · rw [min_eq_right hx]
    rcases le_total (-M) x with ht|ht
    · rw [max_eq_right ht]
    · rw [max_eq_left ht, abs_of_nonpos (by linarith : -M-y ≤ 0),
        abs_of_nonpos (by linarith : x-y ≤ 0)]
      linarith

/-- Approximation on a compact set with a global bound on the approximant. -/
theorem approximate (φ : Entire →ᵇ ℝ) {K : Set Entire} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℕ, ∃ ψ : (Fin d → ℂ) →ᵇ ℝ,
      (∀ v, ‖ψ v‖ ≤ ‖φ‖) ∧ ∀ f ∈ K, ‖ψ (samples d f) - φ f‖ ≤ δ := by
  obtain ⟨a,ha,hnear⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      separates φ.toContinuousMap hK hδ
  obtain ⟨d,g,hg⟩ := ha
  let u : C(Fin d → ℂ, ℝ) :=
    ⟨fun x => clip ‖φ‖ (g x), continuous_const.max (continuous_const.min g.continuous)⟩
  have hb (x : Fin d → ℂ) : ‖u x‖ ≤ ‖φ‖ := clip_bound (norm_nonneg φ) _
  let ψ := BoundedContinuousFunction.mkOfBound u (‖φ‖ + ‖φ‖)
    (fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (hb x) (hb y)))
  refine ⟨d,ψ,hb,fun f hf => ?_⟩
  have ht := hnear f hf
  rw [hg] at ht
  exact (clip_approx (x := g (samples d f)) (φ.norm_coe_le_norm f)).trans ht.le

private theorem integral_approx (ν : Measure Entire) [IsProbabilityMeasure ν]
    (φ ψ : Entire →ᵇ ℝ) (hb : ∀ f, ‖ψ f‖ ≤ ‖φ‖) {K : Set Entire} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) (hnear : ∀ f ∈ K, ‖ψ f - φ f‖ ≤ δ)
    (htail : ν Kᶜ ≤ ENNReal.ofReal (δ / (2 * ‖φ‖ + 1))) :
    dist (∫ f, φ f ∂ν) (∫ f, ψ f ∂ν) ≤ 2 * δ := by
  have h1 : ‖∫ f in K, ψ f - φ f ∂ν‖ ≤ δ := by
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top ν K) hnear).trans ?_
    exact mul_le_of_le_one_right hδ.le measureReal_le_one
  have ht : ν.real Kᶜ ≤ δ / (2 * ‖φ‖ + 1) := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity :
      0 ≤ δ / (2 * ‖φ‖ + 1))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
  have h2 : ‖∫ f in Kᶜ, ψ f - φ f ∂ν‖ ≤ δ := by
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top ν Kᶜ)
      (C := 2 * ‖φ‖ + 1) ?_).trans ?_
    · intro f _
      exact (norm_sub_le _ _).trans (by linarith [hb f,φ.norm_coe_le_norm f])
    · have hp : 0 < 2 * ‖φ‖ + 1 := by positivity
      exact (mul_le_mul_of_nonneg_left ht hp.le).trans
        (mul_div_cancel₀ δ hp.ne').le
  rw [dist_comm, dist_eq_norm, ← integral_sub (ψ.integrable ν) (φ.integrable ν),
    ← integral_add_compl (f := fun f => ψ f - φ f) hK.isClosed.measurableSet
      ((ψ.integrable ν).sub (φ.integrable ν))]
  exact (norm_add_le _ _).trans (by linarith)

variable {ι : Type*} {l : Filter ι} {ν : ι → ProbabilityMeasure Entire}
  {μ : ProbabilityMeasure Entire}

/-- The laws under consideration, including the proposed limit. -/
def laws (ν : ι → ProbabilityMeasure Entire) (μ : ProbabilityMeasure Entire) :
    Set (Measure Entire) := insert μ.toMeasure (range fun i => (ν i).toMeasure)

/-- Weak convergence of the sampled vectors at each finite length. -/
def sampleConvergence (ν : ι → ProbabilityMeasure Entire) (μ : ProbabilityMeasure Entire)
    (l : Filter ι) : Prop :=
  ∀ d : ℕ, ∀ ψ : (Fin d → ℂ) →ᵇ ℝ,
    Tendsto (fun i => ∫ f, ψ (samples d f) ∂(ν i).toMeasure) l
      (𝓝 (∫ f, ψ (samples d f) ∂μ.toMeasure))

/-- Finite-dimensional convergence and tightness imply convergence of the entire laws. -/
theorem weak_of_tight_of_samples (ht : IsTightMeasureSet (laws ν μ))
    (hs : sampleConvergence ν μ l) : Tendsto ν l (𝓝 μ) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_
  intro φ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/8
  have hδ : 0 < δ := by unfold δ; positivity
  have hρ : 0 < ENNReal.ofReal (δ / (2 * ‖φ‖ + 1)) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨K,hK,hprob⟩ :=
    IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht _ hρ
  obtain ⟨d,ψ,hb,hnear⟩ := approximate φ hK hδ
  let g := ψ.compContinuous (samples d)
  have he (ρ : ProbabilityMeasure Entire) (hρ' : ρ.toMeasure ∈ laws ν μ) :
      dist (∫ f, φ f ∂ρ.toMeasure) (∫ f, g f ∂ρ.toMeasure) ≤ 2 * δ :=
    integral_approx ρ.toMeasure φ g (fun f => hb (samples d f)) hK hδ hnear (hprob _ hρ')
  have hμ := he μ (Or.inl rfl)
  have hν (i : ι) := he (ν i) (Or.inr ⟨i,rfl⟩)
  have hg : Tendsto (fun i => ∫ f, g f ∂(ν i).toMeasure) l
      (𝓝 (∫ f, g f ∂μ.toMeasure)) := hs d ψ
  filter_upwards [Metric.tendsto_nhds.mp hg δ hδ] with i hi
  refine (dist_triangle4_right _ _ (∫ f, g f ∂(ν i).toMeasure)
    (∫ f, g f ∂μ.toMeasure)).trans_lt ?_
  have hsum := add_lt_add_of_le_of_lt (add_le_add (hν i) hμ) hi
  exact hsum.trans (by unfold δ; linarith)

/-- With locally bounded second moments, only finite sampled laws remain to check. -/
theorem weak_of_second_moments_of_samples
    (hp : ∀ n : ℕ, ∃ C : ℝ, ∀ ρ ∈ laws ν μ, ∀ z ∈ Metric.sphere (0 : ℂ) ((n:ℝ)+1),
      Integrable (fun f : Entire => ‖f.val z‖ ^ 2) ρ ∧
        (∫ f : Entire, ‖f.val z‖ ^ 2 ∂ρ) ≤ C)
    (hs : sampleConvergence ν μ l) : Tendsto ν l (𝓝 μ) := by
  refine weak_of_tight_of_samples (Montel.tight_of_second_moments _ ?_ hp) hs
  rintro ρ (rfl | ⟨i,rfl⟩) <;> infer_instance

end Window.Cylinders
