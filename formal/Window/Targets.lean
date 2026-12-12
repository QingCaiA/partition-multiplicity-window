import Window.Model
import Window.Derivatives
import Window.Vague
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
Precise targets, not theorem declarations. The propositions in this file carry no
evidence of their own. The proven projection lemmas below consume an explicit
convergence hypothesis. In particular, they do not assert that such a limit exists.
-/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BoundedContinuousFunction Window.Derivatives
namespace Window.Targets
open Window.Model Window.Derivatives

variable {Ω : Type} [MeasurableSpace Ω]
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

/-- Weak convergence against every bounded continuous test, with the exact
uniform measure on unordered partitions on the left. -/
def Weak (a : (n : ℕ) → Nat.Partition n → A) (μ : Measure Ω) (b : Ω → A) : Prop :=
  ∀ φ : A →ᵇ ℝ,
    Tendsto (fun n => (∑ q : Nat.Partition n, φ (a n q)) / Fintype.card (Nat.Partition n))
      atTop (𝓝 (∫ ω, φ (b ω) ∂μ))

theorem Weak.map {a : (n : ℕ) → Nat.Partition n → A}
    {μ : Measure Ω} {b : Ω → A} (hw : Weak a μ b) (f : A → B) (hf : Continuous f) :
    Weak (fun n q => f (a n q)) μ (fun ω => f (b ω)) :=
  fun φ => hw (φ.compContinuous ⟨f,hf⟩)

local instance : MeasurableSpace C(ℝ, ℝ) := borel C(ℝ, ℝ)

def centeredNormal (μ : Measure Ω) (X : Ω → ℝ) (v : ℝ) : Prop :=
  Measurable X ∧ ∃ w : NNReal, w.val = v ∧ μ.map X = gaussianReal 0 w

/-- Brownian law on [0,1] specified using continuous paths and all real
finite linear projections, with covariance min(s,t). -/
def Brownian (μ : Measure Ω) (W : Ω → C(ℝ,ℝ)) : Prop :=
  Measurable W ∧ (∀ᵐ ω ∂μ, W ω 0 = 0) ∧
  ∀ (k : ℕ) (u c : Fin k → ℝ), (∀ i, u i ∈ Icc (0:ℝ) 1) →
    centeredNormal μ (fun ω => ∑ i, c i * W ω (u i))
      (∑ i, ∑ j, c i * c j * min (u i) (u j))

def mesh (N i : ℕ) : ℝ := 1/2 + i / (2 * (N : ℝ))

/-- Left step approximations to the stochastic integral on [1/2,1]. -/
def brownSum (N : ℕ) (W : C(ℝ,ℝ)) (z : ℂ) : ℂ :=
  (Real.sqrt (1 - Real.pi / 4) : ℂ) *
    ∑ i ∈ Finset.range N, Complex.exp (z * mesh N i) *
      ((W (mesh N (i+1)) - W (mesh N i) : ℝ) : ℂ)

def IntegralVersion (μ : Measure Ω) (W : Ω → C(ℝ,ℝ)) (G : Ω → Entire) : Prop :=
  Brownian μ W ∧ Measurable G ∧
  (∀ᵐ ω ∂μ, ∀ x : ℝ, ((G ω).val x).im = 0) ∧
  ∀ z : ℂ, Integrable (fun ω => ‖(G ω).val z‖ ^ 2) μ ∧
    (∀ N : ℕ, 0 < N → Integrable (fun ω => ‖brownSum N (W ω) z - (G ω).val z‖ ^ 2) μ) ∧
    Tendsto (fun N => ∫ ω, ‖brownSum N (W ω) z - (G ω).val z‖ ^ 2 ∂μ) atTop (𝓝 0)

/-- The precise equation (1) statement, including existence of a limiting model. -/
def EntireLimit : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (μ : Measure S), IsProbabilityMeasure μ ∧
    ∃ (W : S → C(ℝ,ℝ)) (G : S → Entire),
      IntegralVersion μ W G ∧ Weak (fun _ q => analyticX q) μ G

def SmoothLimit : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (μ : Measure S), IsProbabilityMeasure μ ∧
    ∃ (W : S → C(ℝ,ℝ)) (G : S → Entire), IntegralVersion μ W G ∧
      ∀ a b : ℝ, a ≤ b →
        Weak (fun _ q => traceMap (Icc a b) (analyticX q)) μ
          (fun ω => traceMap (Icc a b) (G ω))

theorem smooth_of_entire (h : EntireLimit) : SmoothLimit := by
  obtain ⟨S, m, μ, hμ, W, G, hG, h⟩ := h
  exact ⟨S,m,μ,hμ,W,G,hG,fun a b _ => h.map _ (continuous_traceMap (Icc a b))⟩

def DerivativeCovariance : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (W : S → C(ℝ,ℝ)) (G : S → Entire), IntegralVersion μ W G →
    ∀ (x y : ℝ) (r s : ℕ),
      let F := fun ω => iteratedDeriv r (realTrace (G ω)) x * iteratedDeriv s (realTrace (G ω)) y
      Integrable F μ ∧ (∫ ω, F ω ∂μ) =
        (1-Real.pi/4) * ∫ v in (1/2:ℝ)..1, v^(r+s) * Real.exp ((x+y)*v)

def kernel (f g : Vague.Test) : ℝ :=
  let f' := Vague.extendZero f
  let g' := Vague.extendZero g
  (∫ x in Ioi (0:ℝ), f' x * g' x * (Real.exp (-1/x^2) - Real.exp (-2/x^2))) -
    2 * ∫ x in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ),
        f' x * g' y * Real.exp (-1/x^2 - 1/y^2) / (x+y)^3

def OccupancyLaw {k : ℕ} (μ : Measure Ω) (f : Fin k → Vague.Test)
    (Z : Ω → Fin k → ℝ) : Prop :=
  Measurable Z ∧ ∀ c : Fin k → ℝ, centeredNormal μ
    (fun ω => ∑ i, c i * Z ω i)
    (∑ i, ∑ j, c i * c j * kernel (f i) (f j))

/-- All three components are independent, not merely pairwise independent. -/
def IndependentTriple {C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure Ω) (F : Ω → A) (R : Ω → B) (Z : Ω → C) : Prop :=
  ∀ (a : Set A) (b : Set B) (c : Set C), MeasurableSet a → MeasurableSet b → MeasurableSet c →
    μ (F ⁻¹' a ∩ R ⁻¹' b ∩ Z ⁻¹' c) = μ (F ⁻¹' a) * μ (R ⁻¹' b) * μ (Z ⁻¹' c)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
local instance (p : ℝ≥0∞) [Fact (1 ≤ p)] : MeasurableSpace (Vague.Seq p) :=
  borel (Vague.Seq p)

def RankedLaw (μ : Measure Ω) (R : Ω → Vague.Seq p) : Prop :=
  Measurable R ∧ ∃ E : ℕ → Ω → ℝ,
    (∀ j, Measurable (E j)) ∧ iIndepFun E μ ∧
    (∀ x : ℝ, 0 < x → ∀ j, μ.real {ω | x < E j ω} = Real.exp (-x)) ∧
    ∀ᵐ ω ∂μ, StrictAnti (fun i => R ω i) ∧
      ∃ σ : Equiv.Perm ℕ, ∀ j, R ω j = E (σ j) ω / ((σ j : ℝ) + 1)

def RankedLimit (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (μ : Measure S), IsProbabilityMeasure μ ∧
    ∃ (R : S → Vague.Seq p), RankedLaw μ R ∧ Weak (fun _ q => Y p q) μ R

def PointLimit (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (μ : Measure S), IsProbabilityMeasure μ ∧
    ∃ R : S → Vague.Seq p, RankedLaw μ R ∧
      Weak (fun _ q => Vague.points hp (Y p q)) μ (fun ω => Vague.points hp (R ω))

theorem points_of_ranked (hp : p ≠ ⊤) (h : RankedLimit p) : PointLimit p hp := by
  obtain ⟨S,m,μ,hμ,R,hR,hw⟩ := h
  exact ⟨S,m,μ,hμ,R,hR,hw.map _ (Vague.continuous_points hp)⟩

def Joint (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ} (f : Fin k → Vague.Test) : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (μ : Measure S), IsProbabilityMeasure μ ∧
    ∃ (W : S → C(ℝ,ℝ)) (G : S → Entire) (R : S → Vague.Seq p) (Z : S → Fin k → ℝ),
      IntegralVersion μ W G ∧ RankedLaw μ R ∧ OccupancyLaw μ f Z ∧
        IndependentTriple μ G R Z ∧
        Weak (fun _ q => (analyticX q, Y p q, fun i => U (Vague.extendZero (f i)) q)) μ
          (fun ω => (G ω, R ω, Z ω))

def JointLimit : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ →
    ∀ (k : ℕ) (f : Fin k → Vague.Test), Joint p f

set_option maxHeartbeats 1200000 in
theorem Joint.ranked {k : ℕ} {f : Fin k → Vague.Test} (h : Joint p f) :
    RankedLimit p := by
  obtain ⟨S,m,μ,hμ,_,_,R,_,_,hR,_,_,hw⟩ := h
  exact ⟨S,m,μ,hμ,R,hR,hw.map (fun v => v.2.1) (continuous_fst.comp continuous_snd)⟩

set_option maxHeartbeats 1200000 in
theorem Joint.entire {k : ℕ} {f : Fin k → Vague.Test} (h : Joint p f) : EntireLimit := by
  obtain ⟨S,m,μ,hμ,W,G,_,_,hG,_,_,_,hw⟩ := h
  exact ⟨S,m,μ,hμ,W,G,hG,hw.map Prod.fst continuous_fst⟩

end Window.Targets
