import Window.Disk
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Montel compactness and the tightness step in Theorem 1

Uniform pointwise second moments on each fixed circle imply tightness in
the compact-open topology on entire functions. The proof uses the Cauchy
derivative bound, Arzelà–Ascoli and a summable allocation of error probabilities.
-/

noncomputable section
open Filter Set Metric Topology MeasureTheory
open scoped Topology ENNReal NNReal Window.Derivatives

namespace Window.Montel
open Window.Derivatives Window.Disk

theorem closed_entire : IsClosed {f : C(ℂ, ℂ) | Differentiable ℂ f} := by
  apply isClosed_iff_forall_filter.mpr
  intro f l hl hmem hlim
  have ht : Tendsto (fun g : C(ℂ, ℂ) => g) l (𝓝 f) := tendsto_id.mono_right hlim
  have h := (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht).tendstoLocallyUniformlyOn
    (s := univ)
  apply differentiableOn_univ.mp
  apply h.differentiableOn _ isOpen_univ
  filter_upwards [le_principal_iff.mp hmem] with g hg
  exact Differentiable.differentiableOn hg

private theorem cauchy_bound (f : Entire) (u : ℂ) {B : ℝ}
    (hb : ∀ w ∈ sphere u 1, ‖f.val w‖ ≤ B) : ‖deriv f.val u‖ ≤ B := by
  have h := Complex.norm_cderiv_le (show (0:ℝ) < 1 from zero_lt_one) hb
  rwa [Complex.cderiv_eq_deriv isOpen_univ f.property.differentiableOn zero_lt_one
    (subset_univ _), div_one] at h

/-- A family uniformly bounded on every integer disk. -/
def family (B : ℕ → ℝ) : Set Entire :=
  {f | ∀ n : ℕ, ∀ z ∈ closedBall (0 : ℂ) (n : ℝ), ‖f.val z‖ ≤ B n}

theorem family_equicontinuous (B : ℕ → ℝ) :
    Equicontinuous (fun f : family B => (f.val.val : ℂ → ℂ)) := by
  intro x
  let n := ⌈dist x 0 + 2⌉₊
  have hx : dist x 0 + 2 ≤ (n : ℝ) := Nat.le_ceil _
  have hb (f : family B) (z : ℂ) (hz : z ∈ closedBall x 1) :
      ‖deriv f.val.val z‖ ≤ B n := by
    apply cauchy_bound
    intro w hw
    apply f.property n w
    rw [mem_closedBall] at hz ⊢
    rw [mem_sphere] at hw
    linarith [dist_triangle w z x, dist_triangle w x 0]
  apply Metric.equicontinuousAt_iff_right.mpr
  intro η hη
  have hc : Continuous (fun z : ℂ => B n * dist x z) :=
    continuous_const.mul (continuous_const.dist continuous_id)
  have hs : ∀ᶠ z in 𝓝 x, B n * dist x z < η :=
    (hc.tendsto x).eventually (gt_mem_nhds (by simpa using hη))
  filter_upwards [hs, closedBall_mem_nhds x (show (0:ℝ) < 1 from zero_lt_one)] with z h hz
  intro f
  rw [dist_eq_norm] at h ⊢
  exact lt_of_le_of_lt ((convex_closedBall x 1).norm_image_sub_le_of_norm_deriv_le
    (fun w _ => f.val.property w) (hb f) hz (mem_closedBall_self zero_le_one)) h

/-- Montel's theorem on the plane, in the form used for disk exhaustions. -/
theorem compact_closure_family (B : ℕ → ℝ) : IsCompact (closure (family B)) := by
  have hc : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
      C(ℂ, ℂ) → UniformOnFun ℂ ℂ {K | IsCompact K}) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOf_continuous .isCompact_of_weaklyLocallyCompact
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (𝔖 := {K : Set ℂ | IsCompact K}) (F := fun f : Entire => (f.val : ℂ → ℂ))
    (fun _ hk => hk) (hc.comp closed_entire.isClosedEmbedding_subtypeVal)
    (fun K _ => (family_equicontinuous B).equicontinuousOn K) ?_
  intro K _ x _
  refine ⟨closedBall 0 (B ⌈‖x‖⌉₊), isCompact_closedBall _ _, ?_⟩
  intro f hf
  exact mem_closedBall_zero_iff.mpr (hf _ x (mem_closedBall_zero_iff.mpr (Nat.le_ceil _)))

private theorem exceptional_measure (μ : Measure Entire) [IsFiniteMeasure μ]
    (n : ℕ) (δ : ℝ≥0) (hδ : 0 < δ) (C : ℝ)
    (hi : Integrable (fun f => diskNorm n f ^ 2) μ)
    (hb : (∫ f, diskNorm n f ^ 2 ∂μ) ≤ C) :
    μ {f | (|C|+1) / (δ:ℝ) ≤ diskNorm n f ^ 2} ≤ (δ : ℝ≥0∞) := by
  have hδ' : (0:ℝ) < δ := NNReal.coe_pos.mpr hδ
  have h := (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun f => sq_nonneg (diskNorm n f)) hi ((|C|+1) / δ)).trans hb
  rw [← ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.coe_ne_top, ENNReal.coe_toReal]
  apply le_of_mul_le_mul_left _ (show 0 < (|C|+1) / (δ:ℝ) by positivity)
  rw [div_mul_cancel₀ _ hδ'.ne']
  exact le_trans h (by linarith [le_abs_self C])

/-- Tightness from pointwise second moments. The bound may depend arbitrarily
on the radius, but is uniform in the law and the point on each circle. -/
theorem tight_of_second_moments (S : Set (Measure Entire))
    (hf : ∀ μ ∈ S, IsFiniteMeasure μ)
    (hp : ∀ n : ℕ, ∃ C : ℝ, ∀ μ ∈ S, ∀ z ∈ sphere (0 : ℂ) ((n:ℝ)+1),
      Integrable (fun f : Entire => ‖f.val z‖ ^ 2) μ ∧
        (∫ f : Entire, ‖f.val z‖ ^ 2 ∂μ) ≤ C) :
    IsTightMeasureSet S := by
  apply IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro η hη
  obtain ⟨δ,hδ,hsum⟩ := ENNReal.exists_pos_sum_of_countable hη.ne' ℕ
  choose C hC using hp
  let M := fun n : ℕ => ((n:ℝ)+1) * C n
  let A := fun n : ℕ => (|M n|+1) / (δ n : ℝ)
  let B := fun n => Real.sqrt (A n)
  let E := fun n : ℕ => {f : Entire | A n ≤ diskNorm n f ^ 2}
  refine ⟨closure (family B),compact_closure_family B, ?_⟩
  intro μ hμ
  haveI : IsFiniteMeasure μ := hf μ hμ
  have he (n : ℕ) : μ (E n) ≤ (δ n : ℝ≥0∞) := by
    have hb := random_disk_bound (Nat.cast_nonneg n) (F := id) measurable_id (hC n μ hμ)
    exact exceptional_measure μ n (δ n) (hδ n) (M n) hb.1 hb.2
  have hsub : (closure (family B))ᶜ ⊆ ⋃ n, E n := by
    intro f h
    by_contra hnot
    apply h
    apply subset_closure
    intro n z hz
    have hlt : diskNorm n f ^ 2 < A n :=
      lt_of_not_ge (fun hE => hnot (mem_iUnion.mpr ⟨n,hE⟩))
    haveI : CompactSpace (↥(closedBall (0:ℂ) (n:ℝ))) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hnorm : ‖f.val z‖ ≤ diskNorm n f :=
      ContinuousMap.norm_coe_le_norm (f.val.restrict (closedBall (0 : ℂ) n)) ⟨z,hz⟩
    exact hnorm.trans (Real.le_sqrt_of_sq_le hlt.le)
  exact (measure_mono hsub).trans ((measure_iUnion_le E).trans
    ((ENNReal.tsum_le_tsum he).trans hsum.le))

end Window.Montel
