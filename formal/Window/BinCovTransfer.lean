import Window.BinCovForm
import Window.Stability
import Window.TestTransfer

/-! From the centered observable on prefixes to the exact partition score. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal Classical
namespace Window.BinCov
open Window.Model Window.Localization Window.Occupancy

open Window.UnitModel Window.Vague Window.BinTransfer

def rawObs (n : ℕ) (f : Test) (S : Set ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, if m ∈ S then Predictable.weights n f m else 0

def obs (n : ℕ) (f : Test) (S : Set ℕ) : ℝ :=
  rawObs n f S - Deletion.expected (t n) 0 (RankTransfer.J n) (Finset.Icc 1 n)
    (Predictable.weights n f)

theorem raw_prefix (n : ℕ) (f : Test) (ω : ℕ → ℝ) :
    rawObs n f (prefixBins E n ω) =
      Deletion.discrepancy (Local.rows E n) 0 (RankTransfer.J n) (Finset.Icc 1 n)
        (Predictable.weights n f) ω := by
  rw [disc_eq, rawObs,weighted]
  apply Finset.sum_congr rfl
  intro m hm
  have hp : 0 < m := (Finset.mem_Icc.mp hm).1
  simp only [prefixBins,firstValues,mem_setOf_eq,hp,true_and,
    Set.indicator_apply,hit_iff,Local.rows]

theorem obs_prefix (n : ℕ) (f : Test) (ω : ℕ → ℝ) :
    obs n f (prefixBins E n ω) = Stability.U n f ω := by
  rw [obs, raw_prefix]
  exact (Deletion.centered_decomposition _ _ (Nat.zero_le (RankTransfer.J n))
    (Finset.Icc 1 n) (Predictable.weights n f) ω).symm

theorem raw_partition {n : ℕ} (q : Nat.Partition n) (f : Test) :
    rawObs n f (occupied q) = Real.sqrt (eps n) * score (extendZero f) q := by
  unfold rawObs score
  rw [Finset.mul_sum]
  let g := fun m => if m ∈ (occupied q : Set ℕ) then Predictable.weights n f m else 0
  have he : (∑ m ∈ Finset.Icc 1 n, g m) = ∑ m ∈ occupied q, g m := by
    symm
    exact Finset.sum_subset (fun m hm => Finset.mem_Icc.mpr ⟨occupied_pos hm, occupied_bound hm⟩)
      (fun m _ hm => if_neg hm)
  refine Eq.trans ?_ (he.trans ?_)
  · exact Finset.sum_congr rfl fun m _ => by
      by_cases hm : m ∈ occupied q <;> simp [g,hm]
  · refine Finset.sum_congr rfl fun m hm => ?_
    simp [g,hm,Predictable.weights]

theorem obs_centered {n : ℕ} (q : Nat.Partition n) (f : Test) :
    U (extendZero f) q = obs n f (occupied q) - Observable.average n (obs n f) := by
  have hc : (Fintype.card (Nat.Partition n) : ℝ) ≠ 0 :=
    by exact_mod_cast (Fintype.card_pos (α := Nat.Partition n)).ne'
  simp only [U,obs,Observable.average,raw_partition,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
  ring

theorem obs_meas (n : ℕ) (f : Test) :
    Measurable (fun ω => obs n f (RankWeak.bins E n ω)) := by
  have hm (m : ℕ) : MeasurableSet {ω | m ∈ RankWeak.bins E n ω} := by
    have he : {ω | m ∈ RankWeak.bins E n ω} =
        {ω : ℕ → ℝ | 0 < m} ∩ ⋃ j : ℕ, Local.rows E n j ⁻¹' {m} := by
      ext ω
      simp [RankWeak.bins, Localization.values, Local.rows]
    have hs : MeasurableSet {ω : ℕ → ℝ | 0 < m} := by by_cases h : 0 < m <;> simp [h]
    exact he.symm ▸ hs.inter (MeasurableSet.iUnion fun j =>
      (Conditioning.row_measurable unit_rows.scaled _ j) (measurableSet_singleton _))
  have hraw : Measurable (fun ω => rawObs n f (RankWeak.bins E n ω)) :=
    Finset.measurable_sum _ fun m _ => Measurable.ite (hm m) measurable_const measurable_const
  exact hraw.sub measurable_const

private theorem bounded (f : Test) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2 ≤ n → ∀ S : Set ℕ, ‖obs n f S‖ ≤ C / t n ^ 2 := by
  obtain ⟨B,hB,hf,_⟩ := compact_bounds f
  refine ⟨2 * B * (Real.pi^2/6), by positivity,?_⟩
  intro n hn S
  have hp : 0<n := by omega
  have ht := t_pos hp
  have hs : Real.sqrt (eps n) ≤ 1 :=
    Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr (t_lt_one hn).le)
  have hraw (A : Set ℕ) : ‖rawObs n f A‖ ≤ (n:ℝ)*B := by
    unfold rawObs
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ B ?_).trans ?_
    · intro m _
      split
      · rw [Predictable.weights,norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (hf _)
      · simpa using hB.le
    · rw [nsmul_eq_mul,Nat.card_Icc]
      simp
  have hi : ‖∫ ω, rawObs n f (prefixBins E n ω) ∂μ‖ ≤ (n:ℝ)*B := by
    simpa using norm_integral_le_of_norm_le (μ := μ) (integrable_const ((n:ℝ)*B))
      (f := fun ω => rawObs n f (prefixBins E n ω)) (Eventually.of_forall fun _ => hraw _)
  simp_rw [raw_prefix] at hi
  have hgeom : GeometricRows μ (Local.rows E n) (t n) := Stability.geom hp
  rw [Deletion.discrepancy_mean hgeom (Nat.zero_le _) _ _] at hi
  refine (norm_sub_le _ _).trans ((add_le_add (hraw S) hi).trans ?_)
  rw [← SizeLower.scale_identity hp]
  exact le_of_eq (by field_simp; ring)

private theorem mart_bound (f : Test) :
    ∀ᶠ n in atTop, (∫ ω, Stability.U n f ω ^ 2 ∂μ) ≤ Targets.kernel f f + 1 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),(expected_predictable f).eventually_lt_const
    (show Targets.kernel f f < Targets.kernel f f + 1 by linarith)] with n hn h
  rw [(Stability.mart_second hn f).2]
  exact h.le

theorem obs_mean (f : Test) : Tendsto (fun n => Observable.average n (obs n f)) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := bounded f
  have h2 : ∀ᶠ n in atTop, MemLp (Stability.U n f) 2 μ := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (memLp_two_iff_integrable_sq
      ((Stability.mart_past_last n f).meas (Stability.geom hn)).aestronglyMeasurable).mpr
      (Stability.mart_second hn f).1
  have hl := Likelihood.change_of_mean Transfer.likelihood_L2.1 Transfer.likelihood_L2.2
    h2 (mart_bound f)
  have hw : Tendsto (fun n => ∫ ω, Local.ratio μ E n ω * Stability.U n f ω ∂μ) atTop (𝓝 0) := by
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Stability.mart_zero hn f,sub_zero]
  have ha := Observable.allowance_zero 2 C
  have he : Tendsto (fun n => Observable.average n (obs n f) -
      ∫ ω, Local.ratio μ E n ω * Stability.U n f ω ∂μ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ha
    filter_upwards [eventually_ge_atTop (2:ℕ),Observable.transfer_error 2 C] with n hn hin
    have h := hin (obs n f) (hc n hn) (obs_meas n f)
    simp_rw [obs_prefix] at h
    exact h
  simpa only [sub_add_cancel,zero_add] using he.add hw

private theorem second_eventual (f : Test) :
    ∀ᶠ n in atTop, Observable.average n (fun S => obs n f S ^ 2) ≤ 4 * (Targets.kernel f f+1) + 1 := by
  obtain ⟨C,_,hc⟩ := bounded f
  filter_upwards [Observable.transfer_error 4 (C^2), Transfer.ratio_bound,
    eventually_ge_atTop (2:ℕ), (Observable.allowance_zero 4 (C^2)).eventually
      (ge_mem_nhds zero_lt_one),Transfer.likelihood_L2.1,mart_bound f] with n he hb hn ha hl hm
  let F := fun S => obs n f S ^ 2
  have hf (S) : ‖F S‖ ≤ C^2 / t n ^ 4 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) (hc n hn S) 2
    rw [div_pow,← pow_mul] at hp
    unfold F; rw [norm_pow]
    exact hp
  have e := he F hf ((obs_meas n f).pow_const _)
  have hi := (Stability.mart_second (by omega : 0<n) f).1
  have hF (ω) : F (prefixBins E n ω) = Stability.U n f ω ^ 2 := by
    unfold F; rw [obs_prefix]
  simp_rw [hF] at e
  have hmeas : AEStronglyMeasurable (Local.ratio μ E n) μ := by
    have h := hl.aestronglyMeasurable.add_const (1:ℝ)
    simpa using h
  have hh : Integrable (fun ω => Local.ratio μ E n ω * Stability.U n f ω ^ 2) μ :=
    hi.bdd_mul hmeas ⟨4,fun ω => by rw [Real.norm_of_nonneg (hb ω).1]; exact (hb ω).2⟩
  have hw := integral_mono hh (hi.const_mul 4)
    (fun ω => mul_le_mul_of_nonneg_right (hb ω).2 (sq_nonneg _))
  rw [integral_const_mul] at hw
  change Observable.average n F ≤ _
  change Observable.allowance 4 (C^2) n ≤ 1 at ha
  linarith [(abs_le.mp e).2]

theorem uniform_second (f : Test) :
    ∃ B : ℝ, ∀ n : ℕ,
      (∑ q : Nat.Partition n, U (extendZero f) q ^ 2) / Fintype.card (Nat.Partition n) ≤ B := by
  let v := fun n => (∑ q : Nat.Partition n, U (extendZero f) q ^ 2) /
    Fintype.card (Nat.Partition n)
  have hv (n : ℕ) : v n ≤ Observable.average n (fun S => obs n f S ^ 2) := by
    have he (q : Nat.Partition n) : obs n f (occupied q) =
        U (extendZero f) q + Observable.average n (obs n f) := by
      rw [obs_centered, sub_add_cancel]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simp_rw [he, add_sq']
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, sum_U_zero, mul_zero, zero_mul, add_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (second_eventual f)
  obtain ⟨B,hB⟩ := ((Set.finite_lt_nat N).image v).bddAbove
  refine ⟨max B (4 * (Targets.kernel f f + 1) + 1),fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact (hB (Set.mem_image_of_mem _ hn)).trans (le_max_left _ _)
  · exact (hv n).trans ((hN n hn).trans (le_max_right _ _))

end Window.BinCov
