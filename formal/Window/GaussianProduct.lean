import Window.FourierProduct
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.ProductMeasure

/-! Independent standard normal coordinates for the path construction. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
namespace Window.GaussianProduct
open Window.Fourier
variable {ι : Type}

def μ : Measure (ι → ℝ) := Measure.infinitePi (fun _ => gaussianReal 0 1)

instance : IsProbabilityMeasure (μ (ι := ι)) := by unfold μ; infer_instance

def Z (i : ι) (ω : ι → ℝ) := ω i

theorem meas (i : ι) : Measurable (Z i) := measurable_pi_apply i

theorem marginal (i : ι) : μ.map (Z i) = gaussianReal 0 1 := by
  classical
  ext s hs
  rw [Measure.map_apply (meas i) hs]
  have he : Z i ⁻¹' s = Set.pi (↑({i} : Finset ι)) (fun _ => s) := by
    ext ω
    simp [Set.mem_pi,Z]
  rw [he,μ,Measure.infinitePi_pi _ (fun _ _ => hs),Finset.prod_singleton]

theorem independent : iIndepFun (Z (ι := ι)) μ := by
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_
  intro s sets hsets
  have he : (⋂ i ∈ s, Z i ⁻¹' sets i) = Set.pi (↑s) sets := by
    ext ω
    simp [Set.mem_pi,Z]
  rw [he]
  conv_lhs => rw [μ,Measure.infinitePi_pi _ hsets]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← Measure.map_apply (meas i) (hsets i hi),marginal]

private theorem mgf_eq (i : ι) (t : ℝ) : mgf (Z i) μ t = Real.exp (t^2 / 2) := by
  simpa using mgf_gaussianReal (marginal i) t

theorem tail (i : ι) (n : ℕ) :
    μ.real {ω | (n:ℝ) < |Z i ω|} ≤ 2 * Real.exp (1/2) * Real.exp (-1)^n := by
  have hint (t : ℝ) : Integrable (fun ω => Real.exp (t * Z i ω)) μ :=
    Integrable.of_integral_ne_zero ((mgf_eq i t).trans_ne (Real.exp_pos _).ne')
  have h₁ := measure_ge_le_exp_mul_mgf (n:ℝ) zero_le_one (hint 1)
  have h₂ := measure_le_le_exp_mul_mgf (-(n:ℝ)) (by norm_num : (-1:ℝ) ≤ 0) (hint (-1))
  have hs : {ω | (n:ℝ) < |Z i ω|} ⊆
      {ω | (n:ℝ) ≤ Z i ω} ∪ {ω | Z i ω ≤ -(n:ℝ)} := by
    intro ω hw
    change (n:ℝ) < |Z i ω| at hw
    rcases lt_abs.mp hw with h|h
    · exact Or.inl h.le
    · exact Or.inr (by change Z i ω ≤ -(n:ℝ); linarith)
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans ?_))
  rw [mgf_eq,mgf_eq,← Real.exp_nat_mul]
  norm_num
  exact le_of_eq (by ring)

private theorem one_wave (i : ι) (t : ℝ) :
    (∫ ω, wave (t * Z i ω) ∂μ) = Complex.exp (((-t^2/2:ℝ):ℂ)) := by
  have hm : Measurable (fun y => wave (t*y)) :=
    wave_continuous.measurable.comp (measurable_const.mul measurable_id)
  rw [← integral_map (meas i).aemeasurable hm.aestronglyMeasurable,marginal]
  have h := charFun_gaussianReal (μ := 0) (v := 1) t
  rw [charFun_apply_real] at h
  simpa [wave,neg_div] using h

private theorem product_integral {f g : (ι → ℝ) → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hi : IndepFun f g μ) :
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

theorem finite_wave (s : Finset ι) (c : ι → ℝ) :
    (∫ ω, wave (∑ i ∈ s, c i * Z i ω) ∂μ) =
      Complex.exp (((-(∑ i ∈ s, (c i)^2)/2:ℝ):ℂ)) := by
  classical
  let f := fun i ω => wave (c i * Z i ω)
  have hm (i) : Measurable (f i) :=
    wave_continuous.measurable.comp (measurable_const.mul (meas i))
  have hi : iIndepFun f μ := independent.comp (fun i y => wave (c i * y))
    (fun i => wave_continuous.measurable.comp (measurable_const.mul measurable_id))
  have he (s : Finset ι) :
      (∫ ω, ∏ i ∈ s, f i ω ∂μ) = ∏ i ∈ s, ∫ ω, f i ω ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      have hind : IndepFun (fun ω => ∏ j ∈ s, f j ω) (f i) μ := by
        have hx := hi.indepFun_finset_prod_of_not_mem hm his
        have hh : (∏ j ∈ s, f j) = fun ω => ∏ j ∈ s, f j ω := by ext; simp [Finset.prod_apply]
        rwa [hh] at hx
      simp_rw [Finset.prod_insert his]
      rw [product_integral (hm i) (Finset.measurable_prod _ fun j _ => hm j) hind.symm,ih]
  have hw (ω) : wave (∑ i ∈ s, c i * Z i ω) = ∏ i ∈ s, f i ω := by
    simp only [wave,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum,f]
  simp_rw [hw,he]
  have hf (i) : (∫ ω, f i ω ∂μ) = Complex.exp (((-(c i)^2/2:ℝ):ℂ)) := one_wave i _
  simp_rw [hf]
  rw [← Complex.exp_sum,← Complex.ofReal_sum,← Finset.sum_div,Finset.sum_neg_distrib]

end Window.GaussianProduct
