import Window.Observable

/-! Transfer for observables whose bounds grow polynomially in the mesh inverse.
This is needed for precise centering, which is not a bounded test. -/
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology Classical
namespace Window.Observable
open UnitModel Model Estimates RankWeak BinTransfer

def exceptional (n : ℕ) := {ω | RankWeak.bins E n ω ≠ prefixBins E n ω}

def allowance (a : ℕ) (C : ℝ) (n : ℕ) :=
  μ.real (exceptional n) / t n ^ (a+3) * (2*C)

theorem allowance_zero (a : ℕ) (C : ℝ) :
    Tendsto (allowance a C) atTop (𝓝 0) := by
  simpa only [zero_mul] using (BinTransfer.local_small unit_rows (a+3)).mul_const (2*C)

def average (n : ℕ) (f : Set ℕ → ℝ) :=
  (∑ q : Nat.Partition n, f (occupied q)) / Fintype.card (Nat.Partition n)

theorem transfer_error (a : ℕ) (C : ℝ) :
    ∀ᶠ n in atTop, ∀ f : Set ℕ → ℝ, (∀ S, ‖f S‖ ≤ C / t n ^ a) →
    Measurable (fun ω => f (RankWeak.bins E n ω)) →
    |average n f - ∫ ω, Local.ratio μ E n ω * f (prefixBins E n ω) ∂μ| ≤
      allowance a C n := by
  filter_upwards [Transfer.scale_mass, Transfer.prefix_change, eventually_gt_atTop 0] with n hs hp hn
  intro f hb hm
  have ht := t_pos hn
  have hC := le_trans (norm_nonneg (f ∅)) (hb ∅)
  have hi : Integrable (fun ω => f (RankWeak.bins E n ω)) μ :=
    (integrable_const _).mono' hm.aestronglyMeasurable (Eventually.of_forall fun _ => hb _)
  have hd := BinTransfer.diff_bound (ν := μ.restrict (size E n)) hb hm (prefix_meas unit_rows n f)
  have hmono : (μ.restrict (size E n)).real (exceptional n) ≤ μ.real (exceptional n) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (Measure.restrict_apply_le _ _)
  rw [average, ← uniform_integral unit_rows hn f hi, ← hp f ⟨_,hb⟩, ← sub_div,
      ← Real.norm_eq_abs, norm_div, Real.norm_of_nonneg measureReal_nonneg]
  refine (div_le_div_of_nonneg_right
    (hd.trans (mul_le_mul_of_nonneg_right hmono (by positivity))) measureReal_nonneg).trans ?_
  refine (div_le_div_of_nonneg_left (mul_nonneg measureReal_nonneg (by positivity))
    (pow_pos ht 3) hs).trans_eq ?_
  unfold allowance
  rw [pow_add]
  ring

end Window.Observable
