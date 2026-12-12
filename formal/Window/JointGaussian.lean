import Window.JointData
import Window.GaussianProduct
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section
/-!
# Finite Gaussian vectors from positive semidefinite quadratic forms

Symmetrizing the coefficients preserves every quadratic form. A Gram
factorization of the resulting matrix realizes the law on a finite product
of standard normal coordinates, also for singular covariance matrices.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Window.Joint
open Window.Fourier Window.GaussianProduct
variable {k : ℕ}

private def symm (A : Fin k → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => (A i j + A j i) / 2

private theorem symm_quadratic (A : Fin k → Fin k → ℝ) (c : Fin k → ℝ) :
    star c ⬝ᵥ (symm A *ᵥ c) = ∑ i, ∑ j, c i * c j * A i j := by
  have he : star c ⬝ᵥ (symm A *ᵥ c) =
      ∑ i, ∑ j, (c i * c j * A i j + c j * c i * A j i) / 2 := by
    rw [star_trivial]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, symm, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he]
  have hs : (∑ i, ∑ j, c j * c i * A j i) = ∑ i, ∑ j, c i * c j * A i j := Finset.sum_comm
  simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
  rw [hs]
  ring

theorem gram (A : Fin k → Fin k → ℝ)
    (h : ∀ c : Fin k → ℝ, 0 ≤ ∑ i, ∑ j, c i*c j*A i j) :
    ∃ B : Matrix (Fin k) (Fin k) ℝ, ∀ c : Fin k → ℝ,
      (∑ i, ((B *ᵥ c) i)^2) = ∑ i, ∑ j, c i*c j*A i j := by
  have hp : (symm A).PosSemidef := by
    refine ⟨?_, fun c => (h c).trans_eq (symm_quadratic A c).symm⟩
    apply Matrix.ext
    intro i j
    simp [symm, add_comm]
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hp
  refine ⟨B, fun c => ?_⟩
  rw [← symm_quadratic, hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec, star_trivial]
  simp [dotProduct, sq]

private theorem finite_normal (b : Fin k → ℝ) :
    Targets.centeredNormal GaussianProduct.μ
      (fun ω => ∑ i, b i * Z i ω) (∑ i, (b i)^2) := by
  let F := fun ω => ∑ i, b i * Z i ω
  have hm : Measurable F := Finset.measurable_sum _ fun i _ => (meas i).const_mul _
  let v : NNReal := ⟨∑ i, (b i)^2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
  refine ⟨hm,v,rfl,?_⟩
  change GaussianProduct.μ.map F = gaussianReal 0 v
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, charFun_gaussianReal]
  have hmap : (∫ x : ℝ, Complex.exp ((t:ℂ) * x * Complex.I) ∂GaussianProduct.μ.map F) =
      ∫ ω, Complex.exp ((t:ℂ) * F ω * Complex.I) ∂GaussianProduct.μ := by
    exact integral_map hm.aemeasurable
      (show Continuous (fun x : ℝ => Complex.exp ((t:ℂ) * x * Complex.I)) by fun_prop).aestronglyMeasurable
  rw [hmap]
  have he (ω) : Complex.exp ((t:ℂ) * F ω * Complex.I) =
      wave (∑ i, (t * b i) * Z i ω) := by
    simp only [F, wave, mul_assoc, ← Finset.mul_sum, Complex.ofReal_mul]
  simp_rw [he]
  rw [finite_wave Finset.univ (fun i => t * b i)]
  simp only [mul_pow, ← Finset.mul_sum]
  change Complex.exp _ = Complex.exp ((t:ℂ) * ↑(0:ℝ) * Complex.I -
    ((∑ i, (b i)^2 : ℝ):ℂ) * (t:ℂ)^2 / 2)
  congr 1
  push_cast
  ring

/-- Realize each linear projection with the prescribed covariance kernel. -/
theorem occupancy_exists (f : Fin k → Vague.Test)
    (h : ∀ c : Fin k → ℝ, 0 ≤ ∑ i, ∑ j, c i*c j*Targets.kernel (f i) (f j)) :
    ∃ Y, Targets.OccupancyLaw (GaussianProduct.μ (ι := Fin k)) f Y := by
  obtain ⟨B,hB⟩ := gram (fun i j => Targets.kernel (f i) (f j)) h
  let Y := fun (ω : Fin k → ℝ) => ω ᵥ* B
  refine ⟨Y, ?_, ?_⟩
  · apply measurable_pi_lambda
    intro i
    exact Finset.measurable_sum Finset.univ fun j _ => (meas j).mul_const (B j i)
  · intro c
    have he (ω : Fin k → ℝ) : (∑ i, c i * Y ω i) =
        ∑ i, (B *ᵥ c) i * Z i ω := by
      change c ⬝ᵥ (ω ᵥ* B) = (B *ᵥ c) ⬝ᵥ ω
      rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]
    simp_rw [he, ← hB]
    exact finite_normal _

theorem occupancy_char {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Fin k → Vague.Test} {Y : Ω → Fin k → ℝ}
    (hY : Targets.OccupancyLaw ν f Y) (c : Fin k → ℝ) :
    (∫ ω, wave (∑ i, c i * Y ω i) ∂ν) =
      Complex.exp (((-(∑ i, ∑ j, c i*c j*Targets.kernel (f i) (f j)) / 2 : ℝ):ℂ)) := by
  obtain ⟨hm,a,ha,he⟩ := hY.2 c
  rw [← integral_map hm.aemeasurable wave_continuous.measurable.aestronglyMeasurable, he, ← ha]
  have hc := charFun_gaussianReal (μ := 0) (v := a) 1
  rw [charFun_apply_real] at hc
  simpa [wave, neg_div] using hc

end Window.Joint
