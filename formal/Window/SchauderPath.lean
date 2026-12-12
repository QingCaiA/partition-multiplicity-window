import Window.Schauder
import Window.GaussianProduct

/-!
# Almost surely continuous Gaussian paths

A union bound over the 2^k words of level k is summable at the threshold k.
Outside an explicitly measurable null set the Schauder series converges
uniformly. Replacing the path by zero on that null set gives a measurable
map into the space of continuous functions with the compact-open topology.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
namespace Window.Schauder
open Window.GaussianProduct

local instance : MeasurableSpace C(ℝ,ℝ) := borel C(ℝ,ℝ)
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

abbrev law : Measure Sample := GaussianProduct.μ (ι := Index)

private def bad (k : ℕ) : Set Sample :=
  ⋃ w : Word k, {ω | (k : ℝ) < |ω (some ⟨k,w⟩)|}

private theorem bad_measurable (k : ℕ) : MeasurableSet (bad k) :=
  MeasurableSet.iUnion fun w =>
    measurableSet_lt measurable_const (measurable_pi_apply (some ⟨k,w⟩ : Index)).abs

private theorem bad_bound (k : ℕ) :
    law.real (bad k) ≤ 2 * Real.exp (1/2) * (2 * Real.exp (-1))^k := by
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _w : Word k, (2 * Real.exp (1/2) * Real.exp (-1)^k) := by
      exact Finset.sum_le_sum fun w _ => tail (some ⟨k,w⟩ : Index) k
    _ = _ := by
      simp only [Word, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, mul_pow]
      ring

private theorem summable_bad : (∑' k, law (bad k)) ≠ ⊤ := by
  have he : 2 * Real.exp (-1) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)]
  have hs : Summable (fun k => law.real (bad k)) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) bad_bound
      ((summable_geometric_of_lt_one (by positivity) he).mul_left _)
  have heq : ∀ k, law (bad k) = ENNReal.ofReal (law.real (bad k)) :=
    fun _ => (ofReal_measureReal).symm
  rw [funext heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => measureReal_nonneg) hs]
  exact ENNReal.ofReal_ne_top

def good : Set Sample := {ω | ∀ᶠ k in atTop, ω ∉ bad k}

theorem good_measurable : MeasurableSet good := by
  simp only [good, eventually_atTop, setOf_exists, setOf_forall]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iInter fun b =>
    MeasurableSet.iInter fun _ => ?_
  exact (bad_measurable b).compl

theorem good_ae : ∀ᵐ ω ∂law, ω ∈ good := by
  filter_upwards [ae_finite_setOf_mem summable_bad] with ω hw
  obtain ⟨b, hb⟩ := hw.bddAbove
  exact (eventually_gt_atTop b).mono fun k hk hmem => (not_le_of_gt hk) (hb hmem)

private theorem series_uniform {ω : Sample} (hω : ω ∈ good) :
    TendstoUniformly (fun s x => ∑ k ∈ s, level ω k x)
      (fun x => ∑' k, level ω k x) (atTop : Filter (Finset ℕ)) := by
  have hh : ‖rho‖ < 1 := by
    rw [Real.norm_of_nonneg rho_pos.le]
    exact rho_lt_one
  refine tendstoUniformly_tsum_of_cofinite_eventually
    (hasSum_coe_mul_geometric_of_norm_lt_one hh).summable ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [show ∀ᶠ k in atTop, ω ∉ bad k from hω] with k hk
  exact fun x => level_bound (fun w => le_of_not_gt fun h => hk (mem_iUnion.mpr ⟨w,h⟩)) x

private def initial (ω : Sample) : C(ℝ,ℝ) :=
  ⟨fun x => x * ω none, continuous_id.mul continuous_const⟩

private def piece (ω : Sample) (s : Finset ℕ) : C(ℝ,ℝ) :=
  ⟨fun x => ∑ k ∈ s, level ω k x,
    continuous_finset_sum s fun k _ => continuous_level ω k⟩

def approxPath (n : ℕ) (ω : Sample) : C(ℝ,ℝ) :=
  initial ω + piece ω (Finset.range n)

theorem approxPath_apply (n : ℕ) (ω : Sample) (x : ℝ) :
    approxPath n ω x = ∑ i ∈ nodes n, basis i x * Z i ω := by
  rw [sum_nodes]
  rfl

theorem continuous_approxPath (n : ℕ) : Continuous (approxPath n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Sample × ℝ => approxPath n p.1 p.2)
  simp_rw [approxPath_apply]
  apply continuous_finset_sum
  intro i _
  exact ((continuous_basis i).comp continuous_snd).mul
    ((continuous_apply i).comp continuous_fst)

private def seriesPath (ω : Sample) (hω : ω ∈ good) : C(ℝ,ℝ) :=
  ⟨fun x => ∑' k, level ω k x,
    (series_uniform hω).continuous (Eventually.of_forall fun s => (piece ω s).continuous)⟩

open Classical in
def path (ω : Sample) : C(ℝ,ℝ) :=
  if hω : ω ∈ good then initial ω + seriesPath ω hω else 0

theorem path_limit {ω : Sample} (hω : ω ∈ good) :
    Tendsto (fun n => approxPath n ω) atTop (𝓝 (path ω)) := by
  have h : Tendsto (piece ω) atTop (𝓝 (seriesPath ω hω)) :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr
      (series_uniform hω).tendstoLocallyUniformly
  rw [path, dif_pos hω]
  exact tendsto_const_nhds.add (h.comp tendsto_finset_range)

theorem path_measurable : Measurable path := by
  classical
  let P := fun n ω => if ω ∈ good then approxPath n ω else 0
  have hm : ∀ n, Measurable (P n) := fun n =>
    Measurable.ite good_measurable (continuous_approxPath n).measurable measurable_const
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro ω
  by_cases hω : ω ∈ good
  · simpa only [P, if_pos hω] using path_limit hω
  · simp only [P, if_neg hω, path, dif_neg hω]
    exact tendsto_const_nhds

theorem evaluation_limit {ω : Sample} (hω : ω ∈ good) (x : ℝ) :
    Tendsto (fun n => approxPath n ω x) atTop (𝓝 (path ω x)) :=
  ((continuous_eval_const x).tendsto _).comp (path_limit hω)

theorem path_zero (ω : Sample) : path ω 0 = 0 := by
  by_cases hω : ω ∈ good
  · have hz : ∀ n, approxPath n ω 0 = 0 := by
      intro n
      change (0:ℝ) * ω none + (∑ k ∈ Finset.range n, level ω k 0) = 0
      simp [level]
    have h := evaluation_limit hω 0
    simp_rw [hz] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · rw [path, dif_neg hω]
    rfl

end Window.Schauder
