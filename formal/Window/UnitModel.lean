import Window.RankWeak
import Mathlib.Probability.ProductMeasure

/-!
A concrete realization of countably many independent rate-one exponential
coordinates. Finite rectangles determine the marginals and independence.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Window.UnitModel

local instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasureExponential zero_lt_one

def μ : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => expMeasure 1)

instance : IsProbabilityMeasure μ := by
  unfold μ
  infer_instance

def E (j : ℕ) (ω : ℕ → ℝ) : ℝ := ω j

theorem marginal (j : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    μ (E j ⁻¹' s) = expMeasure 1 s := by
  have he : E j ⁻¹' s = Set.pi (↑({j} : Finset ℕ)) (fun _ => s) := by
    ext ω
    simp [Set.mem_pi, E]
  rw [he, μ, Measure.infinitePi_pi _ (fun _ _ => hs), Finset.prod_singleton]

theorem independent : iIndepFun E μ := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s sets hsets
  have he : (⋂ j ∈ s, E j ⁻¹' sets j) = Set.pi (↑s) sets := by
    ext ω
    simp [Set.mem_pi, E]
  rw [he, μ, Measure.infinitePi_pi _ hsets]
  exact Finset.prod_congr rfl (fun j hj => (marginal j (hsets j hj)).symm)

theorem tail (v : ℝ) (hv : 0 < v) (j : ℕ) :
    μ.real {ω | v < E j ω} = Real.exp (-v) := by
  change μ.real (E j ⁻¹' Ioi v) = _
  have he : μ.real (E j ⁻¹' Ioi v) = (expMeasure 1).real (Ioi v) :=
    congrArg ENNReal.toReal (marginal j measurableSet_Ioi)
  rw [he, ← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one,
    ← cdf_eq_real]
  change 1 - exponentialCDFReal 1 v = _
  rw [exponentialCDFReal_eq zero_lt_one, if_pos hv.le, one_mul, sub_sub_cancel]

theorem unit_rows : RankWeak.UnitRows μ E :=
  ⟨fun j => measurable_pi_apply j, independent, tail⟩

end Window.UnitModel
