import Window.BinCovTransfer
import Window.JointGaussian
import Window.JointEmpirical
import Window.Gaussian

/-!
# Weak occupancy limits from scalar Fourier convergence

Every real projection of a finite test list is a single compactly supported
test. The scalar law is coupled with the covariance identity, uniform second
moments, and a finite product of standard Gaussian variables.
-/
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction ENNReal
namespace Window.Joint
open Window.Model Window.Targets Window.Fourier

variable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f : Fin k → Vague.Test} {Z : Ω → Fin k → ℝ}

private theorem coord_square (hZ : OccupancyLaw μ f Z) (i : Fin k) :
    Integrable (fun ω => (Z ω i)^2) μ := by
  have h := (Gaussian.normal_second
    (hZ.2 (fun j => if i = j then 1 else 0))).1.integrable_sq
  simpa only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] using h

private theorem empirical_integrable {D : Type} [MeasurableSpace D] [MeasurableSingletonClass D]
    (n : ℕ) (X : Nat.Partition n → D) (g : D → ℝ) :
    Integrable g (empirical n X).toMeasure := by
  have hp : (Fintype.card (Nat.Partition n) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Nat.Partition n)).ne'
  exact (integrable_finset_sum_measure.mpr (fun _ _ => integrable_dirac)).smul_measure
    (ENNReal.inv_ne_top.mpr hp)

private theorem second_occupancy (hZ : OccupancyLaw μ f Z)
    (hm : ∀ g : Vague.Test, ∃ B : ℝ, ∀ n : ℕ,
      (∑ q : Nat.Partition n, Model.U (Vague.extendZero g) q ^ 2) /
        Fintype.card (Nat.Partition n) ≤ B) :
    Characteristic.SecondMoments
      (fun n => empirical n (occ f n)) (imageLaw μ hZ.1) := by
  intro i
  obtain ⟨B,hB⟩ := hm (f i)
  let g := fun y : Fin k → ℝ => (y i)^2
  have hg : Measurable g := (measurable_pi_apply i).pow_const (2:ℕ)
  refine ⟨max B (∫ ω, (Z ω i)^2 ∂μ),?_⟩
  rintro _ (rfl | ⟨n,rfl⟩)
  · exact ⟨(integrable_map_measure hg.aestronglyMeasurable hZ.1.aemeasurable).mpr
       (coord_square hZ i),
      (integral_map hZ.1.aemeasurable hg.aestronglyMeasurable).trans_le (le_max_right _ _)⟩
  exact ⟨empirical_integrable n (occ f n) g,
    (empirical_real n (occ f n) g).trans_le ((hB n).trans (le_max_left _ _))⟩

theorem occupancy_weak (hZ : OccupancyLaw μ f Z)
    (hm : ∀ g : Vague.Test, ∃ B : ℝ, ∀ n : ℕ,
      (∑ q : Nat.Partition n, Model.U (Vague.extendZero g) q ^ 2) /
        Fintype.card (Nat.Partition n) ≤ B)
    (hlin : ∀ {n : ℕ} (c : Fin k → ℝ) (q : Nat.Partition n),
      Model.U (Vague.extendZero (∑ i, c i • f i)) q =
      ∑ i, c i * Model.U (Vague.extendZero (f i)) q)
    (hker : ∀ c : Fin k → ℝ,
      Targets.kernel (∑ i, c i • f i) (∑ i, c i • f i) =
      ∑ i, ∑ j, c i * c j * Targets.kernel (f i) (f j))
    (h : ∀ g : Vague.Test, Tendsto (fun n => avg n (fun q =>
      wave (Model.U (Vague.extendZero g) q))) atTop
      (𝓝 ((Real.exp (-Targets.kernel g g / 2) : ℝ) : ℂ))) :
    Targets.Weak (occ f) μ Z := by
  have hc : Characteristic.CharConvergence
      (fun n => empirical n (occ f n)) (imageLaw μ hZ.1) := by
    intro c
    have hlim := h (∑ i, c i • f i)
    simp_rw [hlin, hker, Complex.ofReal_exp] at hlim
    have he : (∫ z, Characteristic.chi c z ∂(imageLaw μ hZ.1).toMeasure) =
        Complex.exp (((-(∑ i, ∑ j, c i * c j * Targets.kernel (f i) (f j)) / 2 : ℝ):ℂ)) :=
      (integral_map hZ.1.aemeasurable (Characteristic.chi_continuous c).aestronglyMeasurable).trans
        (occupancy_char hZ c)
    rw [he]
    exact hlim.congr' (Eventually.of_forall fun n => (empirical_complex n (occ f n)
      (Characteristic.chi c)).symm)
  have hw := Characteristic.weak_of_second_moments (second_occupancy hZ hm) hc
  intro φ
  have hφ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw φ
  have he : (∫ x, φ x ∂(imageLaw μ hZ.1).toMeasure) = ∫ ω, φ (Z ω) ∂μ :=
    integral_map hZ.1.aemeasurable φ.continuous.measurable.aestronglyMeasurable
  simpa only [empirical_real, he] using hφ

/-- From scalar characteristic functions on actual partitions to the joint
Gaussian law for every finite family of test functions. -/
theorem occupancy_of_scalar
    (h : ∀ g : Vague.Test, Tendsto (fun n => avg n (fun q =>
      wave (Model.U (Vague.extendZero g) q))) atTop
      (𝓝 ((Real.exp (-Targets.kernel g g / 2) : ℝ) : ℂ))) :
    Estimates.OccupancyLimit := by
  intro d fs
  obtain ⟨Y,hY⟩ := occupancy_exists fs (BinCov.kernel_psd fs)
  exact ⟨Fin d → ℝ, inferInstance, GaussianProduct.μ, inferInstance,
    Y, hY, occupancy_weak hY BinCov.uniform_second (fun c q => BinCov.U_lin fs c q)
      (BinCov.kernel_lin fs) h⟩

end Window.Joint
