import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# From weak convergence on entire functions to joint smooth convergence

This file formalizes the last implication of Theorem 1 of the accompanying paper.
The input is convergence of probability laws in the compact-open topology on entire
functions. The target records all derivatives of the real trace simultaneously.
Its topology is the subspace topology from the product of continuous function spaces.
On a compact interval, each factor thus uses uniform convergence.

For arbitrary complex-valued entire functions we take the real part on the real axis.
For functions real on the real axis this is exactly their real trace.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction

namespace Window.Derivatives

/-- The compact-open topology is inherited from the continuous maps. -/
abbrev Entire := {f : C(ℂ, ℂ) // Differentiable ℂ f}

theorem entire_iteratedDeriv (f : Entire) (r : ℕ) :
    Differentiable ℂ (iteratedDeriv r f.val) := by
  induction r with
  | zero => rw [iteratedDeriv_zero]; exact f.property
  | succ r ih =>
    rw [iteratedDeriv_succ, ← differentiableOn_univ]
    exact ih.differentiableOn.deriv isOpen_univ

/-- Compact-open convergence controls every derivative, for arbitrary filter limits. -/
theorem tendsto_iteratedDeriv {ι : Type*} {l : Filter ι} {F : ι → Entire}
    {f : Entire} (h : Tendsto F l (𝓝 f)) (r : ℕ) :
    TendstoLocallyUniformly (fun i => iteratedDeriv r (F i).val)
      (iteratedDeriv r f.val) l := by
  rw [← tendstoLocallyUniformlyOn_univ]
  induction r with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
      ((continuous_subtype_val.tendsto f).comp h)).tendstoLocallyUniformlyOn
  | succ r ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (Eventually.of_forall fun i =>
      (entire_iteratedDeriv (F i) r).differentiableOn) isOpen_univ

def complexDerivative (r : ℕ) (f : Entire) : C(ℂ, ℂ) :=
  ⟨iteratedDeriv r f.val, (entire_iteratedDeriv f r).continuous⟩

theorem continuous_complexDerivative (r : ℕ) : Continuous (complexDerivative r) := by
  refine continuous_iff_continuousAt.mpr fun f => ?_
  exact ContinuousMap.tendsto_of_tendstoLocallyUniformly
    (F := complexDerivative r) (f := complexDerivative r f)
    (tendsto_iteratedDeriv (tendsto_id (x := 𝓝 f)) r)

/-- The actual one-variable real function on the real axis. -/
def realTrace (f : Entire) (x : ℝ) : ℝ := (f.val (x : ℂ)).re

theorem smooth_realTrace (f : Entire) : ContDiff ℝ ∞ (realTrace f) :=
  f.property.contDiff.real_of_complex

/-- Real iterated derivatives agree with the real parts of the holomorphic ones. -/
theorem iteratedDeriv_realTrace (f : Entire) (r : ℕ) :
    iteratedDeriv r (realTrace f) = fun x : ℝ => (iteratedDeriv r f.val (x : ℂ)).re := by
  induction r with
  | zero => simp only [iteratedDeriv_zero]; rfl
  | succ r ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    exact ((entire_iteratedDeriv f r (x : ℂ)).hasDerivAt.real_of_complex).deriv

/-- Smooth traces on a set, represented by the restriction of every derivative
of a globally smooth function. The order-zero coordinate is the function itself. -/
abbrev SmoothTrace (K : Set ℝ) :=
  {g : ℕ → C(↥K, ℝ) // ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧
    ∀ (r : ℕ) (x : K), g r x = iteratedDeriv r u x.val}

def restriction (K : Set ℝ) : C(↥K, ℂ) :=
  ⟨fun x => (x.val : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩

def reMap : C(ℂ, ℝ) := ⟨Complex.re, Complex.continuous_re⟩

def traceMap (K : Set ℝ) (f : Entire) : SmoothTrace K :=
  ⟨fun r => reMap.comp ((complexDerivative r f).comp (restriction K)),
    realTrace f, smooth_realTrace f, fun r x => by
      rw [iteratedDeriv_realTrace]; rfl⟩

theorem traceMap_apply (K : Set ℝ) (f : Entire) (r : ℕ) (x : K) :
    (traceMap K f).val r x = iteratedDeriv r (realTrace f) x.val := by
  rw [iteratedDeriv_realTrace]
  rfl

/-- All orders, on a single probability space of smooth traces. -/
theorem continuous_traceMap (K : Set ℝ) : Continuous (traceMap K) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun r => (ContinuousMap.continuous_postcomp reMap).comp
    ((ContinuousMap.continuous_precomp (restriction K)).comp (continuous_complexDerivative r))

/-- The topology on these smooth traces is precisely simultaneous uniform convergence
of all orders on any closed bounded interval, including the endpoint values. -/
theorem tendsto_interval_iff {ι : Type*} {l : Filter ι} {a b : ℝ}
    {F : ι → SmoothTrace (Set.Icc a b)} {g : SmoothTrace (Set.Icc a b)} :
    Tendsto F l (𝓝 g) ↔ ∀ r : ℕ,
      TendstoUniformly (fun i x => (F i).val r x) (g.val r) l := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  exact forall_congr' fun _ => ContinuousMap.tendsto_iff_tendstoUniformly

scoped instance : MeasurableSpace Entire := borel Entire
scoped instance : BorelSpace Entire := ⟨rfl⟩
scoped instance (K : Set ℝ) : MeasurableSpace (SmoothTrace K) := borel (SmoothTrace K)
scoped instance (K : Set ℝ) : BorelSpace (SmoothTrace K) := ⟨rfl⟩

/-- The law of the joint sequence of real derivatives on a set. -/
def traceLaw (K : Set ℝ) (μ : ProbabilityMeasure Entire) : ProbabilityMeasure (SmoothTrace K) :=
  μ.map (continuous_traceMap K).measurable.aemeasurable

/-- Theorem 1, derivative corollary, conditional on the entire-function weak limit. -/
theorem weak_convergence_traceLaw {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure Entire} {μ : ProbabilityMeasure Entire}
    (h : Tendsto μs l (𝓝 μ)) (K : Set ℝ) :
    Tendsto (fun i => traceLaw K (μs i)) l (𝓝 (traceLaw K μ)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ h (continuous_traceMap K)

/-- Bounded continuous functionals of the full smooth trace converge in expectation. -/
theorem convergence_interval_tests {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure Entire} {μ : ProbabilityMeasure Entire}
    (h : Tendsto μs l (𝓝 μ)) (a b : ℝ) (φ : SmoothTrace (Set.Icc a b) →ᵇ ℝ) :
    Tendsto (fun i => ∫ g, φ g ∂(traceLaw (Set.Icc a b) (μs i)).toMeasure) l
      (𝓝 (∫ g, φ g ∂(traceLaw (Set.Icc a b) μ).toMeasure)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (weak_convergence_traceLaw h (Set.Icc a b)) φ

end Window.Derivatives
