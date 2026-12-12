import Window.Lattice

/-! The lattice error is independent of the chosen realization of the
model. Both the full and truncated laws transfer by pushforward. -/
noncomputable section
open MeasureTheory Filter ProbabilityTheory Set
namespace Window.Realization
open Local

variable {S : Type} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
  {e : ℕ → S → ℝ}

def embed (e : ℕ → S → ℝ) (ω : S) (i : ℕ) := e i ω

theorem unit_marginal (h : RankWeak.UnitRows ν e) (j : ℕ) :
    ν.map (e j) = expMeasure 1 := by
  let σ := Equiv.swap 0 j
  have h' : RankWeak.UnitRows ν (fun i => e (σ i)) :=
    ⟨fun _ => h.meas _, h.indep.precomp σ.injective, fun _ ha _ => h.tail _ ha _⟩
  simpa [RankTransfer.row, σ] using Extremes.row_law h'.scaled 0

theorem preserves (h : RankWeak.UnitRows ν e) :
    MeasurePreserving (embed e) ν UnitModel.μ := by
  have hm : Measurable (embed e) := measurable_pi_lambda _ h.meas
  refine ⟨hm,?_⟩
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasureExponential one_pos
  unfold UnitModel.μ
  apply Measure.eq_infinitePi
  intro s t ht
  have he : embed e ⁻¹' Set.pi (↑s) t = ⋂ i ∈ s, e i ⁻¹' t i := by
    ext ω
    simp [Set.mem_pi, embed]
  rw [Measure.map_apply hm (MeasurableSet.pi (Finset.countable_toSet _) ht), he,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp h.indep s ht)]
  exact Finset.prod_congr rfl fun i hi => by
    rw [← Measure.map_apply (h.meas i) (ht i hi),unit_marginal h]

theorem local_limit (h : RankWeak.UnitRows ν e) : LocalLimit ν e := by
  have hp := preserves h
  obtain ⟨err,herr,hb⟩ := (show LocalLimit UnitModel.μ UnitModel.E from Fourier.local_limit)
  refine ⟨err,herr,?_⟩
  filter_upwards [hb] with n hn
  intro start hs
  obtain ⟨hi,h₀⟩ := hn start hs
  have hi' : Integrable (weight UnitModel.E n start) (ν.map (embed e)) := by
    rw [hp.map_eq]; exact hi
  have he : (∫ ω, weight e n start ω ∂ν) =
      ∫ ω, weight UnitModel.E n start ω ∂UnitModel.μ := by
    have hh := integral_map hp.measurable.aemeasurable hi'.aestronglyMeasurable
    rw [hp.map_eq] at hh
    exact hh.symm
  refine ⟨(integrable_map_measure hi'.aestronglyMeasurable hp.measurable.aemeasurable).mp hi',?_⟩
  intro a
  have hae : ν.real (event e n start a) = UnitModel.μ.real (event UnitModel.E n start a) := by
    rw [← hp.map_eq,map_measureReal_apply hp.measurable (Fourier.event_meas n start a)]
    rfl
  rw [hae, distance, he]
  exact h₀ a

theorem all_local_estimates : Estimates.BothLocalEstimates :=
  fun _ _ _ _ _ h => ⟨local_limit h, Assembly.small_shift h⟩

end Window.Realization
