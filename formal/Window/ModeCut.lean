import Window.BlocksData

/-!
# Removing the outside modes on a whole disk

In Section 6 the first d physical rows and the rows after B₀ up to K
are discarded from P. We prove an explicit estimate for the expected
squared supremum, first in terms of the discarded harmonic mass, then
in logarithmic form. All row indices below start at zero.
-/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped Topology Window.Derivatives
namespace Window.ModeCut
open Window.Model Window.Deletion Window.Estimates Window.Derivatives

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : ℕ → Ω → ℝ} {n d : ℕ} {z : ℂ} {R : ℝ}

/-- Physical indices j with d < j ≤ B₀. -/
def keep (d n : ℕ) := Finset.Ico d (Blocks.k n)
def drop (d n : ℕ) := Finset.range (K n) \ keep d n
def loss (d n : ℕ) := ∑ j ∈ drop d n, ((j:ℝ)+1)⁻¹

def partialP (E : ℕ → Ω → ℝ) (n : ℕ) (s : Finset ℕ) (ω : Ω) (z : ℂ) :=
  (1 / Real.sqrt (H n) : ℂ) * ∑ j ∈ s,
    Approx.phase n j z / (Real.sqrt ((j:ℝ)+1) : ℂ) *
      ((Real.sqrt (E j ω) - Real.sqrt Real.pi / 2 : ℝ) : ℂ)

omit [MeasurableSpace Ω] in
theorem cut_identity (hh : 1 ≤ H n) (E : ℕ → Ω → ℝ) (d : ℕ) (ω : Ω) (z : ℂ) :
    P E n ω z - partialP E n (keep d n) ω z = partialP E n (drop d n) ω z := by
  have hs : keep d n ⊆ Finset.range (K n) := fun _ h =>
    Finset.mem_range.mpr ((Finset.mem_Ico.mp h).2.trans_le (Blocks.k_le hh))
  change partialP E n (Finset.range (K n)) ω z - _ = _
  unfold partialP drop
  rw [← mul_sub,Finset.sum_sdiff_eq_sub hs]

private def raw (E : ℕ → Ω → ℝ) (n : ℕ) (z : ℂ) (j : ℕ) (ω : Ω) :=
  ((Approx.beta n j : ℂ) * Approx.phase n j z) * (Real.sqrt (E j ω) : ℂ)

omit [IsProbabilityMeasure μ] in
private theorem independent (hE : RankWeak.UnitRows μ E) (n : ℕ) (z : ℂ) :
    iIndepFun (raw E n z) μ :=
  hE.indep.comp (fun j x => ((Approx.beta n j : ℂ) * Approx.phase n j z) *
    (Real.sqrt x : ℂ)) (fun _ =>
      (Complex.continuous_ofReal.measurable.comp measurable_id.sqrt).const_mul _)

private theorem second_sqrt (hE : RankWeak.UnitRows μ E) (j : ℕ) :
    (∫ ω, ‖(Real.sqrt (E j ω) : ℂ)‖^2 ∂μ) = 1 := by
  have h : (∫ ω, ‖E j ω‖ ∂μ) = 1 := by
    simpa only [Real.rpow_one,show Real.Gamma (1+1)=1 by norm_num] using
      Approx.moment hE (show (0:ℝ)<1 by norm_num) j
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [Approx.positiveE hE j] with ω hw
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hw.le,
    Real.norm_of_nonneg hw.le]

private theorem raw_L2 (hE : RankWeak.UnitRows μ E) (n : ℕ) (z : ℂ) (j : ℕ) :
    MemLp (raw E n z j) 2 μ := by
  have hs : MemLp (fun ω => (Real.sqrt (E j ω) : ℂ)) 2 μ :=
    (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.measurable.comp (hE.meas j).sqrt).aestronglyMeasurable).mpr
      (Integrable.of_integral_ne_zero ((second_sqrt hE j).trans_ne one_ne_zero))
  exact hs.const_mul _

private theorem raw_bound (hE : RankWeak.UnitRows μ E) (hn : 2 ≤ n)
    (hz : ‖z‖ ≤ R) {j : ℕ} (hj : j ∈ Finset.range (K n)) :
    (∫ ω, ‖raw E n z j ω‖^2 ∂μ) ≤ (Real.exp R ^ 2 / H n) * ((j:ℝ)+1)⁻¹ := by
  have hp := H_pos hn
  have hβ : Approx.beta n j ^ 2 = ((j:ℝ)+1)⁻¹ / H n := by
    rw [Approx.beta,mul_pow,div_pow,div_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (by positivity)]
    ring
  unfold raw
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have he : (∫ ω, (Real.sqrt (E j ω))^2 ∂μ) = 1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using second_sqrt hE j
  rw [integral_const_mul,he,mul_one]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (Approx.phase_bound hn hj hz) 2) (sq_nonneg _)).trans ?_
  rw [hβ]
  exact le_of_eq (by ring)

private theorem centered (hE : RankWeak.UnitRows μ E) (n : ℕ) (z : ℂ) (s : Finset ℕ) (ω : Ω) :
    partialP E n s ω z = (∑ j ∈ s, raw E n z j ω) -
      ∫ η, ∑ j ∈ s, raw E n z j η ∂μ := by
  rw [integral_finset_sum _ (fun j _ => (raw_L2 hE n z j).integrable one_le_two),
    ← Finset.sum_sub_distrib, partialP,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [raw]
  unfold raw
  rw [integral_const_mul,integral_complex_ofReal,Approx.sqrt_mean hE,Approx.beta]
  push_cast
  ring

theorem pointwise (hE : RankWeak.UnitRows μ E) (hn : 2 ≤ n)
    (hz : ‖z‖ ≤ R) (d : ℕ) :
    Integrable (fun ω => ‖partialP E n (drop d n) ω z‖^2) μ ∧
    (∫ ω, ‖partialP E n (drop d n) ω z‖^2 ∂μ) ≤ Real.exp R ^ 2 * (loss d n / H n) := by
  simp_rw [centered hE]
  have hr := raw_L2 hE n z
  have hs : MemLp (fun ω => ∑ j ∈ drop d n, raw E n z j ω) 2 μ :=
    memLp_finset_sum _ (fun j _ => hr j)
  have hu := hs.sub (memLp_const (∫ η, ∑ j ∈ drop d n, raw E n z j η ∂μ))
  refine ⟨(memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu,
    (Moment.variance_bound (independent hE n z) hr (drop d n)).trans ?_⟩
  refine (Finset.sum_le_sum (s := drop d n)
    fun j hj => raw_bound hE hn hz (Finset.mem_sdiff.mp hj).1).trans ?_
  unfold loss
  rw [← Finset.mul_sum]
  exact le_of_eq (by ring)

private def eval (n : ℕ) (s : Finset ℕ) (v : ℕ → ℝ) (z : ℂ) :=
  (1 / Real.sqrt (H n) : ℂ) * ∑ j ∈ s,
    Approx.phase n j z / (Real.sqrt ((j:ℝ)+1) : ℂ) *
      ((Real.sqrt (v j) - Real.sqrt Real.pi / 2 : ℝ) : ℂ)

private theorem eval_differentiable (n : ℕ) (s : Finset ℕ) (v : ℕ → ℝ) :
    Differentiable ℂ (eval n s v) := by
  unfold eval Approx.phase
  apply Differentiable.const_mul
  refine Differentiable.sum fun j _ => ?_
  exact ((Complex.differentiable_exp.comp (differentiable_id.mul_const _)).div_const _).mul_const _

private def field (n : ℕ) (s : Finset ℕ) (v : ℕ → ℝ) : Entire :=
  ⟨⟨eval n s v,(eval_differentiable n s v).continuous⟩,eval_differentiable n s v⟩

private theorem field_continuous (n : ℕ) (s : Finset ℕ) : Continuous (field n s) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun w : (ℕ → ℝ) × ℂ => eval n s w.1 w.2)
  unfold eval Approx.phase
  fun_prop

/-- Squared disk supremum of P minus its middle rows. -/
def discarded (E : ℕ → Ω → ℝ) (d n : ℕ) (R : ℝ) (ω : Ω) :=
  sSup ((fun z => ‖P E n ω z - partialP E n (keep d n) ω z‖^2) ''
    closedBall (0:ℂ) R)

omit [MeasurableSpace Ω] in
private theorem discarded_eq (E : ℕ → Ω → ℝ) (hh : 1 ≤ H n) (d : ℕ)
    (hR : 0 ≤ R) (ω : Ω) :
    discarded E d n R ω = Disk.diskNorm R (field n (drop d n) (fun j => E j ω)) ^ 2 := by
  unfold discarded
  simp_rw [cut_identity hh]
  let F := field n (drop d n) (fun j => E j ω)
  have hi : IsGreatest ((fun z => ‖partialP E n (drop d n) ω z‖^2) ''
      closedBall (0:ℂ) R) (Disk.diskNorm R F ^ 2) := by
    obtain ⟨z,hz,he⟩ := Disk.diskNorm_eq_max hR F
    refine ⟨⟨z,hz,?_⟩,?_⟩
    · rw [he]; rfl
    · rintro _ ⟨w,hw,rfl⟩
      haveI : CompactSpace (↥(closedBall (0 : ℂ) R)) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm
        (F.val.restrict (closedBall (0:ℂ) R)) ⟨w,hw⟩) 2
  exact hi.csSup_eq

/-- The disk estimate before simplifying the two harmonic sums. -/
theorem disk_bound (hE : RankWeak.UnitRows μ E) (hn : 2 ≤ n) (hh : 1 ≤ H n)
    (d : ℕ) (hR : 0 ≤ R) :
    Integrable (discarded E d n R) μ ∧
    (∫ ω, discarded E d n R ω ∂μ) ≤
      (R+1)^2 * Real.exp (R+1)^2 * (loss d n / H n) := by
  let F := fun ω => field n (drop d n) (fun j => E j ω)
  have hm : Measurable F :=
    (field_continuous n (drop d n)).measurable.comp (measurable_pi_lambda _ hE.meas)
  have hb := Disk.disk_second_moment hR hm (B := Real.exp (R+1)^2 * (loss d n / H n))
    (μ := μ) (fun z hz => pointwise hE hn (mem_closedBall_zero_iff.mp hz) d)
  rw [show discarded E d n R = fun ω => Disk.diskNorm R (F ω)^2 from
    funext (discarded_eq E hh d hR),mul_assoc]
  exact hb

private theorem harmonic_sum (k : ℕ) :
    (∑ j ∈ Finset.range k, ((j:ℝ)+1)⁻¹) = (harmonic k:ℝ) := by
  simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,
    Nat.cast_add,Nat.cast_one]

/-- For a fixed number of low rows, the exact harmonic cost of the two cuts. -/
theorem loss_formula (hh : 1 ≤ H n) (hd : d ≤ Blocks.k n) :
    loss d n = (harmonic d : ℝ) + ((harmonic (K n):ℝ) - (harmonic (Blocks.k n):ℝ)) := by
  have hk := Blocks.k_le hh
  have he : drop d n = Finset.range d ∪ Finset.Ico (Blocks.k n) (K n) := by
    ext j
    simp only [drop,keep,Finset.mem_sdiff,Finset.mem_range,Finset.mem_Ico,Finset.mem_union]
    omega
  have hdis : Disjoint (Finset.range d) (Finset.Ico (Blocks.k n) (K n)) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      not_le_of_gt ((Finset.mem_range.mp h₁).trans_le hd) (Finset.mem_Ico.mp h₂).1
  have hsum := Finset.sum_range_add_sum_Ico (fun j : ℕ => ((j:ℝ)+1)⁻¹) hk
  rw [harmonic_sum,harmonic_sum] at hsum
  rw [loss,he,Finset.sum_union hdis,harmonic_sum]
  linarith

theorem logarithmic_loss (hn : 2 ≤ n) (hh : 1 ≤ H n) (hd : d ≤ Blocks.k n) :
    loss d n ≤ 2 + Real.log d + Real.log (H n) := by
  have hH := H_pos hn
  have hp : 0 < (K n:ℝ) :=
    Nat.cast_pos.mpr (row_cutoff (t_pos (show 0 < n by omega)) (t_lt_one hn).le).1
  have hs := log_le_harmonic_floor ((K n:ℝ) / H n) (by positivity)
  rw [Real.log_div hp.ne' hH.ne'] at hs
  change Real.log (K n) - Real.log (H n) ≤ (harmonic (Blocks.k n):ℝ) at hs
  rw [loss_formula hh hd]
  linarith [harmonic_le_one_add_log d,harmonic_le_one_add_log (K n)]

/-- Explicit logarithmic version of the estimate in Section 6. -/
theorem logarithmic_disk_bound (hE : RankWeak.UnitRows μ E) (hn : 2 ≤ n)
    (hh : 1 ≤ H n) (hd : d ≤ Blocks.k n) (hR : 0 ≤ R) :
    (∫ ω, discarded E d n R ω ∂μ) ≤ (R+1)^2 * Real.exp (R+1)^2 *
      ((2 + Real.log d + Real.log (H n)) / H n) :=
  (disk_bound hE hn hh d hR).2.trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (logarithmic_loss hn hh hd) (H_pos hn).le) (by positivity))

/-- Any lower cutoff eventually below the slowly growing cutoff d(n) works. -/
theorem vanishing (hE : RankWeak.UnitRows μ E) (hR : 0 ≤ R)
    {D : ℕ → ℕ} (hD : ∀ᶠ n in atTop, D n ≤ Blocks.d n) :
    (∀ᶠ n in atTop, Integrable (discarded E (D n) n R) μ) ∧
      Tendsto (fun n => ∫ ω, discarded E (D n) n R ω ∂μ) atTop (𝓝 0) := by
  have hh := Kernel.tendsto_H.eventually (eventually_ge_atTop (1:ℝ))
  refine ⟨?_,?_⟩
  · filter_upwards [eventually_ge_atTop (2:ℕ),hh] with n hn he
    exact (disk_bound hE hn he (D n) hR).1
  have h := Blocks.discarded_mass.const_mul ((R+1)^2 * Real.exp (R+1)^2)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hh] with n he
    exact integral_nonneg fun ω => by rw [discarded_eq E he (D n) hR]; exact sq_nonneg _
  · filter_upwards [eventually_ge_atTop (2:ℕ),hh,hD] with n hn he hd
    have hsub : drop (D n) n ⊆ Blocks.outer n := by
      intro j hj
      obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hj
      exact Finset.mem_sdiff.mpr ⟨h₁, fun h₃ => h₂ (Finset.Ico_subset_Ico hd le_rfl h₃)⟩
    refine (disk_bound hE hn he (D n) hR).2.trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      (H_pos hn).le) (by positivity)

/-- For every fixed disk and every fixed d, the discarded
supremum norm converges to zero in L². -/
theorem fixed_discarded_limit (hE : RankWeak.UnitRows μ E) (d : ℕ) (hR : 0 ≤ R) :
    (∀ᶠ n in atTop, Integrable (discarded E d n R) μ) ∧
      Tendsto (fun n => ∫ ω, discarded E d n R ω ∂μ) atTop (𝓝 0) :=
  vanishing hE hR (D := fun _ => d) (Blocks.d_grows.eventually (eventually_ge_atTop d))

end Window.ModeCut
