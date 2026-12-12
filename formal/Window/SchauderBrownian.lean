import Window.SchauderPath

/-!
# Brownian motion via the dyadic series

For each finite real projection the variance of a path truncation tends
to the required quadratic form in the kernel min(s,t). The characteristic
functions converge by dominated convergence, including when the quadratic
form vanishes. The resulting continuous process satisfies Targets.Brownian.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
namespace Window.Schauder
open Window.GaussianProduct Window.Fourier

local instance : MeasurableSpace C(ℝ,ℝ) := borel C(ℝ,ℝ)
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {d : ℕ}

def coef (u c : Fin d → ℝ) (a : Index) := ∑ i, c i * basis a (u i)
def quadratic (u c : Fin d → ℝ) := ∑ i, ∑ j, c i * c j * min (u i) (u j)

private theorem swap_sums (s : Finset Index) (g : Index → Fin d → Fin d → ℝ) :
    (∑ a ∈ s, ∑ i, ∑ j, g a i j) = ∑ i, ∑ j, ∑ a ∈ s, g a i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem variance_limit (u c : Fin d → ℝ) (hu : ∀ i, u i ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => ∑ a ∈ nodes n, (coef u c a)^2)
      atTop (𝓝 (quadratic u c)) := by
  have he (n : ℕ) : (∑ a ∈ nodes n, (coef u c a)^2) =
      ∑ i, ∑ j, c i * c j * (∑ a ∈ nodes n, basis a (u i) * basis a (u j)) := by
    simp_rw [coef, sq, Finset.sum_mul, Finset.mul_sum]
    rw [swap_sums]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => ?_
    ring
  simp_rw [he]
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    (covariance_limit (hu i) (hu j)).const_mul _

theorem quadratic_nonneg (u c : Fin d → ℝ) (hu : ∀ i, u i ∈ Icc (0:ℝ) 1) :
    0 ≤ quadratic u c :=
  ge_of_tendsto (variance_limit u c hu)
    (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem projection_cf (u c : Fin d → ℝ) (hu : ∀ i, u i ∈ Icc (0:ℝ) 1) :
    (∫ ω, wave (∑ i, c i * path ω (u i)) ∂law) =
      Complex.exp (((-quadratic u c / 2 : ℝ) : ℂ)) := by
  have h1 : Tendsto (fun n =>
      ∫ ω, wave (∑ i, c i * approxPath n ω (u i)) ∂law)
      atTop (𝓝 (∫ ω, wave (∑ i, c i * path ω (u i)) ∂law)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_
      (integrable_const _) (fun _ => Eventually.of_forall fun _ => (wave_norm _).le) ?_
    · intro n
      have hc : Continuous (fun ω => ∑ i, c i * approxPath n ω (u i)) :=
        continuous_finset_sum _ fun i _ => continuous_const.mul
          ((continuous_eval_const _).comp (continuous_approxPath n))
      exact (wave_continuous.comp hc).aestronglyMeasurable
    · filter_upwards [good_ae] with ω hω
      exact (wave_continuous.tendsto _).comp
        (tendsto_finset_sum _ fun i _ => (evaluation_limit hω (u i)).const_mul (c i))
  have h2 := Complex.continuous_exp.continuousAt.tendsto.comp
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((variance_limit u c hu).neg.div_const 2))
  refine tendsto_nhds_unique h1 (h2.congr ?_)
  intro n
  have he (ω : Sample) : (∑ i, c i * approxPath n ω (u i)) =
      ∑ a ∈ nodes n, coef u c a * Z a ω := by
    simp_rw [approxPath_apply, coef, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  simp only [Function.comp_apply, he]
  exact (finite_wave (nodes n) (coef u c)).symm

theorem projection_normal (u c : Fin d → ℝ) (hu : ∀ i, u i ∈ Icc (0:ℝ) 1) :
    Targets.centeredNormal law (fun ω => ∑ i, c i * path ω (u i)) (quadratic u c) := by
  let F := fun ω => ∑ i, c i * path ω (u i)
  have hm : Measurable F :=
    Finset.measurable_sum _ fun i _ =>
      (((continuous_eval_const (u i)).measurable.comp path_measurable).const_mul (c i))
  let v : NNReal := ⟨quadratic u c, quadratic_nonneg u c hu⟩
  refine ⟨hm, v, rfl, ?_⟩
  change law.map F = gaussianReal 0 v
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, charFun_gaussianReal]
  have hmap : (∫ x : ℝ, Complex.exp ((t:ℂ) * x * Complex.I) ∂law.map F) =
      ∫ ω, Complex.exp ((t:ℂ) * F ω * Complex.I) ∂law := by
    exact integral_map hm.aemeasurable
      (show Continuous (fun x : ℝ => Complex.exp ((t:ℂ) * x * Complex.I)) by fun_prop).aestronglyMeasurable
  rw [hmap]
  have he (ω) : Complex.exp ((t:ℂ) * F ω * Complex.I) =
      wave (∑ i, (t * c i) * path ω (u i)) := by
    simp only [F, wave, mul_assoc, ← Finset.mul_sum, Complex.ofReal_mul]
  have hq : quadratic u (fun i => t*c i) = quadratic u c * t^2 := by
    unfold quadratic
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [he]
  rw [projection_cf u (fun i => t*c i) hu, hq]
  change Complex.exp _ =
    Complex.exp ((t:ℂ) * ↑(0:ℝ) * Complex.I - (quadratic u c : ℂ) * (t:ℂ)^2 / 2)
  congr 1
  push_cast
  ring

theorem brownian : Targets.Brownian law path :=
  ⟨path_measurable, Eventually.of_forall path_zero, fun _ u c hu => projection_normal u c hu⟩

/-- A concrete probability space with a continuous Brownian motion on [0,1]. -/
theorem exists_brownian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∃ W : Ω → C(ℝ,ℝ), Targets.Brownian μ W :=
  ⟨Sample, inferInstance, law, inferInstance, path, brownian⟩

end Window.Schauder
