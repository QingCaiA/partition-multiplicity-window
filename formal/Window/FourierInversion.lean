import Window.FourierProduct

/-! Lattice inversion with the exact phase, centering and scale used in (2). -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace Window.Fourier
open Window.UnitModel Window.Local
variable {n : ℕ}

theorem scale_pos (hn : 0 < n) : 0 < scale n := by
  have ht := Model.t_pos hn
  unfold scale Model.eps
  positivity

theorem cf_cont (hn : 0 < n) (start : ℕ) : Continuous (cf n start) := by
  let F := fun θ ω => wave (θ * weight E n start ω)
  have hm := (weight_integrable hn start).aestronglyMeasurable
  refine continuous_of_dominated (F := F) (bound := fun _ => (1:ℝ)) ?_ ?_
    (integrable_const _) ?_
  · exact fun _ => wave_continuous.comp_aestronglyMeasurable (hm.const_mul _)
  · exact fun _ => Eventually.of_forall fun _ => (wave_norm _).le
  · exact Eventually.of_forall fun _ => wave_continuous.comp (continuous_id.mul continuous_const)

theorem centered_cont (hn : 0 < n) (start : ℕ) : Continuous (centered n start) :=
  (cf_cont hn start).mul (wave_continuous.comp (continuous_id.neg.mul continuous_const))

theorem wave_orthogonal (z : ℤ) :
    (∫ θ in -Real.pi..Real.pi, wave (θ * z)) =
      if z = 0 then ((2*Real.pi:ℝ):ℂ) else 0 := by
  split
  · rename_i h
    simp [h, wave, intervalIntegral.integral_const, Complex.real_smul, two_mul]
  · rename_i h
    let c : ℂ := (z:ℂ)*Complex.I
    have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have he (θ : ℝ) : wave (θ * z) = Complex.exp (c * (θ:ℂ)) := by
      unfold wave c
      push_cast
      congr 1
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    have heq : Complex.exp (c * Real.pi) = Complex.exp (c * ((-Real.pi:ℝ):ℂ)) := by
      rw [show c * Real.pi = (z:ℂ)*(2*Real.pi*Complex.I) +
        c * ((-Real.pi:ℝ):ℂ) by unfold c; push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    rw [heq, sub_self, zero_div]

theorem natural_sample (hn : 0 < n) (start : ℕ) :
    ∀ᵐ ω ∂μ, ∃ m : ℕ, weight E n start ω = m ∧
      ∀ a : ℤ, ω ∈ event E n start a ↔ (m : ℤ) = a := by
  filter_upwards [partial_eventually hn start] with ω hw
  let A (k : ℕ) := ∑ j ∈ Finset.Ico start k, (j+1) * rows E n j ω
  have he (k : ℕ) : partialWeight n start k ω = (A k : ℝ) := by
    simp only [partialWeight, A, PrefixVariance.term, Nat.cast_sum, Nat.cast_mul, Nat.cast_succ]
  obtain ⟨m,hm⟩ := hw.exists
  refine ⟨A m, hm.symm.trans (he m), ?_⟩
  have hA : ∀ᶠ k in atTop, A k = A m := by
    filter_upwards [hw] with k hk
    exact_mod_cast ((he k).symm.trans (hk.trans (hm.symm.trans (he m))))
  intro a
  change (∀ᶠ k in atTop, (A k:ℤ) = a) ↔ _
  constructor
  · intro ha
    obtain ⟨k,hk,heq⟩ := (hA.and ha).exists
    rwa [hk] at heq
  · intro h
    exact hA.mono fun _ hj => by rwa [hj]

theorem event_meas (n start : ℕ) (a : ℤ) :
    MeasurableSet (event E n start a) := by
  let S (k : ℕ) := fun ω => ((∑ j ∈ Finset.Ico start k,
    (j+1) * rows E n j ω : ℕ) : ℤ)
  have hm (k : ℕ) : Measurable (S k) :=
    (measurable_of_countable (fun j : ℕ => (j:ℤ))).comp
      (Finset.measurable_sum _ fun i _ =>
        (Conditioning.row_measurable unit_rows.scaled (Model.t n) i).const_mul (i+1))
  have he : event E n start a = ⋃ m : ℕ, ⋂ k ≥ m, S k ⁻¹' {a} := by
    ext ω
    simp only [event, mem_iUnion, mem_iInter, mem_setOf_eq, mem_preimage,
      mem_singleton_iff, eventually_atTop, S]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => hm k (measurableSet_singleton _)

theorem inversion (hn : 0 < n) (start : ℕ) (a : ℤ) :
    (∫ θ in -Real.pi..Real.pi, cf n start θ * wave (-θ * a)) =
      ((2 * Real.pi * μ.real (event E n start a) : ℝ) : ℂ) := by
  classical
  have hmeas := (weight_integrable hn start).aestronglyMeasurable
  let Y := hmeas.mk _
  let F := fun θ ω => wave (θ * (Y ω - a))
  have he (θ : ℝ) : cf n start θ * wave (-θ * a) = ∫ ω, F θ ω ∂μ := by
    rw [cf, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hmeas.ae_eq_mk] with ω hw
    change wave (θ * weight E n start ω) * wave (-θ * a) = wave (θ * (Y ω - a))
    rw [← wave_add, show weight E n start ω = Y ω from hw]
    congr 1
    ring
  have hpi := neg_le_self (Real.pi_pos.le)
  let ν := volume.restrict (Ioc (-Real.pi) Real.pi)
  haveI : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hfm : Measurable (Function.uncurry F) := wave_continuous.measurable.comp
    (measurable_fst.mul ((hmeas.measurable_mk.comp measurable_snd).sub measurable_const))
  have hi : Integrable (Function.uncurry F) (ν.prod μ) :=
    (integrable_const (1:ℝ)).mono' hfm.aestronglyMeasurable
      (Eventually.of_forall fun _ => (wave_norm _).le)
  simp_rw [he]
  rw [intervalIntegral.integral_of_le hpi, integral_integral_swap hi]
  have heq : (fun ω => ∫ θ, F θ ω ∂ν) =ᵐ[μ]
      (event E n start a).indicator (fun _ => ((2*Real.pi:ℝ):ℂ)) := by
    filter_upwards [natural_sample hn start, hmeas.ae_eq_mk] with ω hω hw
    obtain ⟨m,hval,hev⟩ := hω
    change (∫ θ in Ioc (-Real.pi) Real.pi, wave (θ * (Y ω - a))) = _
    rw [← intervalIntegral.integral_of_le hpi,
      show Y ω - a = (((m:ℤ)-a:ℤ):ℝ) by rw [show Y ω = (m:ℝ) from hw.symm.trans hval]; push_cast; rfl,
      wave_orthogonal, Set.indicator_apply]
    simp only [hev, sub_eq_zero]
  rw [integral_congr_ae heq, integral_indicator_const _ (event_meas _ _ _), Complex.real_smul,
    Complex.ofReal_mul, mul_comm]
  push_cast
  rfl

def band (n : ℕ) := Ioc (-Real.pi / scale n) (Real.pi / scale n)
def windowed (n start : ℕ) : ℝ → ℂ :=
  (band n).indicator (fun u => centered n start (scale n * u))
def offset (n start : ℕ) (a : ℤ) := scale n * (mean n start - (a:ℝ))

theorem windowed_meas (hn : 0 < n) (start : ℕ) :
    Measurable (windowed n start) :=
  ((centered_cont hn start).comp (continuous_const.mul continuous_id)).measurable.indicator
    measurableSet_Ioc

theorem windowed_integrable (hn : 0 < n) (start : ℕ) :
    Integrable (windowed n start) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact ((centered_cont hn start).comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem scaled_inversion (hn : 0 < n) (start : ℕ) (a : ℤ) :
    (∫ u : ℝ, windowed n start u * wave (u * offset n start a)) =
      ((2 * Real.pi * (μ.real (event E n start a) / scale n) : ℝ) : ℂ) := by
  have hs := scale_pos hn
  let f := fun θ => cf n start θ * wave (-θ * a)
  have he (u : ℝ) : windowed n start u * wave (u * offset n start a) =
      (band n).indicator (fun v => f (scale n * v)) u := by
    by_cases hu : u ∈ band n
    · rw [windowed, Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      change cf n start (scale n*u) * wave (-(scale n*u)*mean n start) * wave _ =
        cf n start (scale n*u) * wave (-(scale n*u)*a)
      rw [mul_assoc, ← wave_add]
      unfold offset
      congr 2
      ring
    · simp only [windowed, Set.indicator_of_not_mem hu, zero_mul]
  simp_rw [he]
  rw [integral_indicator (show MeasurableSet (band n) from measurableSet_Ioc)]
  unfold band
  rw [← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right
    (neg_le_self Real.pi_pos.le) hs.le), intervalIntegral.integral_comp_mul_left f hs.ne',
    mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
  unfold f
  rw [inversion hn, Complex.real_smul]
  push_cast
  ring

end Window.Fourier
