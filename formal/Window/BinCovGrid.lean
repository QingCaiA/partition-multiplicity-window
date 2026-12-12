import Window.Occupancy
import Window.GeometricMean
import Mathlib.MeasureTheory.Integral.Prod

/-! Step functions for varying-mesh Riemann sums on the positive half-line. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal Classical
namespace Window.BinCov
open Window.Model Window.Localization Window.Occupancy

def idx (n : ℕ) (x : ℝ) := ⌊x / eps n⌋₊
def bin (n : ℕ) (x : ℝ) := idx n x + 1
def right (n : ℕ) (x : ℝ) := eps n * bin n x

theorem eps_pos {n : ℕ} (hn : 0 < n) : 0 < eps n := Real.sqrt_pos.mpr (t_pos hn)
theorem eps_sq {n : ℕ} (hn : 0 < n) : eps n ^ 2 = t n := Real.sq_sqrt (t_pos hn).le
theorem eps_lim : Tendsto eps atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using RankTransfer.mesh_zero.sqrt

theorem idx_meas (n : ℕ) : Measurable (idx n) :=
  (Nat.floor_mono (R := ℝ)).measurable.comp (measurable_id.div_const _)
theorem bin_meas (n : ℕ) : Measurable (bin n) := (idx_meas n).add_const _

theorem right_bounds {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ right n x ∧ right n x ≤ x + eps n := by
  have he := eps_pos hn
  have ht := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one (x / eps n))
  have hl := (le_div_iff₀ he).mp (Nat.floor_le (div_nonneg hx he.le))
  unfold right bin idx
  rw [Nat.cast_succ]
  constructor <;> linarith

theorem right_lim {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => right n x) atTop (𝓝 x) := by
  have h : Tendsto (fun n => x + eps n) atTop (𝓝 x) := by
    simpa only [add_zero] using eps_lim.const_add x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact (eventually_gt_atTop (0:ℕ)).mono fun _ hn => (right_bounds hn hx.le).1
  · exact (eventually_gt_atTop (0:ℕ)).mono fun _ hn => (right_bounds hn hx.le).2

theorem idx_lt_eventually {L : ℕ → ℕ}
    (hL : Tendsto (fun n => eps n * (L n : ℝ)) atTop atTop) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᶠ n in atTop, idx n x < L n := by
  filter_upwards [eventually_gt_atTop (0:ℕ),hL.eventually (eventually_gt_atTop (max x 0))]
    with n hn h
  have hp := eps_pos hn
  apply (Nat.floor_lt (div_nonneg hx hp.le)).mpr
  rw [div_lt_iff₀ hp,mul_comm]
  exact (le_max_left _ _).trans_lt h

theorem eps_mul_J : Tendsto (fun n => eps n * (RankTransfer.J n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ ((tendsto_pow_atTop (show 3 ≠ 0 by decide)).comp Kernel.tendsto_H)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (div_le_iff₀' (eps_pos hn)).mp (Nat.le_ceil _)

theorem eps_mul_n : Tendsto (fun n : ℕ => eps n * (n : ℝ)) atTop atTop := by
  have hl := (tendsto_nhdsWithin_iff.mpr ⟨eps_lim,(eventually_gt_atTop (0:ℕ)).mono
    (fun n hn => eps_pos hn)⟩ : Tendsto eps atTop (𝓝[>] 0)).inv_tendsto_nhdsGT_zero
  have h := ((tendsto_pow_atTop (show 3 ≠ 0 by decide)).comp hl).const_mul_atTop
    (by positivity : 0 < Real.pi^2 / 6)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change Real.pi^2 / 6 * (eps n)⁻¹ ^ 3 = _
  rw [← SizeLower.scale_identity hn,← eps_sq hn]
  have he := eps_pos hn
  field_simp
  ring


theorem grid_integral {n : ℕ} (hn : 0 < n) (L : ℕ) (F : ℕ → ℝ) :
    (∫ v in Ioi (0:ℝ), if idx n v < L then F (idx n v) else 0) =
      eps n * ∑ j ∈ Finset.range L, F j := by
  have he := eps_pos hn
  let A (j : ℕ) := Ico ((j : ℝ)*eps n) ((j+1:ℝ)*eps n)
  let ν := (volume : Measure ℝ).restrict (Ici 0)
  have hi (j) : Integrable ((A j).indicator (fun _ => F j)) ν := by
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    exact (continuous_const.integrableOn_Icc (μ := ν)).mono_set Ico_subset_Icc_self
  have hm (j) : ν.real (A j) = eps n := by
    have hsub : A j ⊆ Ici 0 := fun _ h => le_trans (by positivity) h.1
    rw [show ν = volume.restrict (Ici 0) from rfl,measureReal_restrict_apply measurableSet_Ico,
      inter_eq_self_of_subset_left hsub,Real.volume_real_Ico]
    simp only [add_mul,one_mul,add_sub_cancel_left,max_eq_left he.le]
  rw [← integral_Ici_eq_integral_Ioi]
  calc
    _ = ∫ v, ∑ j ∈ Finset.range L, (A j).indicator (fun _ => F j) v ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
      have hiff (j) : idx n v = j ↔ v ∈ A j := by
        rw [idx,Nat.floor_eq_iff (div_nonneg hv he.le),le_div_iff₀ he,div_lt_iff₀ he]
        rfl
      simp only [Set.indicator_apply,← hiff,Finset.sum_ite_eq,Finset.mem_range]
    _ = _ := by
      rw [integral_finset_sum _ (fun j _ => hi j),Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [integral_indicator_const _ measurableSet_Ico,hm,smul_eq_mul]

/-- A dominated staircase criterion, allowing the summand and the cutoff to vary. -/
theorem grid_limit {L : ℕ → ℕ} (hL : Tendsto (fun n => eps n * (L n : ℝ)) atTop atTop)
    {F : ℕ → ℕ → ℝ} {g b : ℝ → ℝ}
    (hg : ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun n => F n (idx n v)) atTop (𝓝 (g v)))
    (hb : IntegrableOn b (Ioi 0))
    (hdom : ∀ᶠ n in atTop, ∀ v : ℝ, 0 < v → ‖F n (idx n v)‖ ≤ b v) :
    Tendsto (fun n => eps n * ∑ j ∈ Finset.range (L n), F n j) atTop
      (𝓝 (∫ v in Ioi (0:ℝ), g v)) := by
  let U n v := if idx n v < L n then F n (idx n v) else 0
  have hu (n) : Measurable (U n) :=
    (measurable_of_countable (fun j => if j < L n then F n j else 0)).comp (idx_meas n)
  have h := tendsto_integral_filter_of_dominated_convergence (F := U) (f := g)
    (μ := volume.restrict (Ioi 0)) (l := atTop) b
    (Eventually.of_forall fun n => (hu n).aestronglyMeasurable)
  have hd : ∀ᶠ n in atTop, ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), ‖U n v‖ ≤ b v := by
    filter_upwards [hdom] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    unfold U
    split
    · exact hn v hv
    · rw [norm_zero]; exact (norm_nonneg _).trans (hn v hv)
  refine (h hd hb ?_).congr' ?_
  · filter_upwards [hg,ae_restrict_mem measurableSet_Ioi] with v hv hp
    exact hv.congr' ((idx_lt_eventually hL (le_of_lt hp)).mono fun _ he => (if_pos he).symm)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact grid_integral hn _ _

end Window.BinCov
