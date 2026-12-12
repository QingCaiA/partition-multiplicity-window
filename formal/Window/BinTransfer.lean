import Window.RankWeak
import Window.Likelihood

/-!
Transfer of occupied-bin statistics from the finite-row likelihood to uniform
partitions. We make the size lower bound, prefix change-of-measure identity and
mean-square likelihood control explicit assumptions. All uses of full-row versus
prefix observables are controlled separately under each measure.
-/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Window.BinTransfer
open Window.RankWeak

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : ℕ → Ω → ℝ} {L : ℕ → Ω → ℝ}

def size (E : ℕ → Ω → ℝ) (n : ℕ) :=
  Conditioning.sizeEvent (Model.t n) (fun j ω => RankTransfer.row E ω j) n

def prefixBins (E : ℕ → Ω → ℝ) (n : ℕ) :=
  Localization.firstValues
    (Conditioning.row (Model.t n) (fun j ω => RankTransfer.row E ω j)) (RankTransfer.J n)

/-- The exact change-of-measure identity on the observable prefix. -/
def PrefixIdentity (μ : Measure Ω) (E : ℕ → Ω → ℝ) (L : ℕ → Ω → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ f : Set ℕ → ℝ, (∃ C : ℝ, ∀ S, ‖f S‖ ≤ C) →
    (∫ ω in size E n, f (prefixBins E n ω) ∂μ) / μ.real (size E n) =
      ∫ ω, L n ω * f (prefixBins E n ω) ∂μ

omit [IsProbabilityMeasure μ] in
/-- A finite prefix lies in a countable discrete space, so every functional
    of its occupied set is measurable. -/
theorem prefix_meas (h : UnitRows μ E) (n : ℕ) (f : Set ℕ → ℝ) :
    Measurable (fun ω => f (prefixBins E n ω)) := by
  let z : Ω → Fin (RankTransfer.J n) → ℕ := fun ω j =>
    Conditioning.row (Model.t n) (fun j ω => RankTransfer.row E ω j) j.val ω
  let g : (Fin (RankTransfer.J n) → ℕ) → ℝ := fun v =>
    f {m | 0 < m ∧ ∃ j, v j = m}
  have hz : Measurable z := measurable_pi_lambda _
    (fun j => Conditioning.row_measurable h.scaled _ j.val)
  have he : (fun ω => f (prefixBins E n ω)) = g ∘ z := by
    funext ω
    apply congrArg f
    ext m
    change (0 < m ∧ ∃ j < RankTransfer.J n, _ = m) ↔ (0 < m ∧ ∃ j, z ω j = m)
    exact and_congr_right fun _ =>
      ⟨fun ⟨j,hj,he⟩ => ⟨⟨j,hj⟩,he⟩, fun ⟨j,he⟩ => ⟨j.val,j.isLt,he⟩⟩
  rw [he]
  exact (measurable_of_countable g).comp hz

omit [MeasurableSpace Ω] in
private theorem bins_at_atom {n : ℕ} (q : Nat.Partition n) {ω : Ω}
    (hω : ω ∈ Conditioning.atom (Model.t n) (fun j ω => RankTransfer.row E ω j) q) :
    bins E n ω = (Model.occupied q : Set ℕ) := by
  ext m
  rw [Finset.mem_coe, Model.mem_occupied]
  have he (j : ℕ) : Conditioning.row (Model.t n) (fun j ω => RankTransfer.row E ω j) j ω =
      q.parts.count (j+1) := mem_iInter.mp hω j
  constructor
  · rintro ⟨hm,j,hj⟩
    exact ⟨hm,j+1, (he j).symm.trans hj⟩
  · rintro ⟨hm,j,hj⟩
    cases j with
    | zero =>
      have h0 := q.parts_pos (Multiset.count_pos.mp (hj.symm ▸ hm))
      exact (lt_irrefl _ h0).elim
    | succ j => exact ⟨hm,j,(he j).trans hj⟩

/-- Exact conversion of the conditioned expectation into a finite mean. -/
theorem uniform_integral (h : UnitRows μ E) {n : ℕ} (hn : 0 < n)
    (f : Set ℕ → ℝ) (hf : Integrable (fun ω => f (bins E n ω)) μ) :
    (∫ ω in size E n, f (bins E n ω) ∂μ) / μ.real (size E n) =
      (∑ q : Nat.Partition n, f (Model.occupied q)) / Fintype.card (Nat.Partition n) := by
  let A := fun q : Nat.Partition n =>
    Conditioning.atom (Model.t n) (fun j ω => RankTransfer.row E ω j) q
  have hm : ∀ q, MeasurableSet (A q) := fun q => MeasurableSet.iInter fun j =>
    (Conditioning.row_measurable h.scaled _ j) (measurableSet_singleton _)
  change (∫ ω in ⋃ q, A q, f (bins E n ω) ∂μ) / μ.real (size E n) = _
  rw [integral_iUnion hm (Conditioning.atom_disjoint _ _ _) hf.integrableOn,
    tsum_fintype, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  have hconst : EqOn (fun ω => f (bins E n ω)) (fun _ => f (Model.occupied q)) (A q) :=
    fun _ hw => congrArg f (bins_at_atom q hw)
  have hprob : μ.real (A q) / μ.real (size E n) = 1 / Fintype.card (Nat.Partition n) := by
    have hh := (Conditioning.conditional_uniform h.scaled (Model.t_pos hn) q).2
    have hs : A q ⊆ size E n := subset_iUnion A q
    change μ.real (A q ∩ size E n) / μ.real (size E n) = _ at hh
    rw [inter_eq_self_of_subset_left hs] at hh
    exact hh
  rw [setIntegral_congr_fun (hm q) hconst, setIntegral_const, smul_eq_mul,
    mul_comm, mul_div_assoc, hprob, mul_one_div]

private theorem diff_bound {ν : Measure Ω} [IsFiniteMeasure ν]
    {n : ℕ} {f : Set ℕ → ℝ} {C : ℝ} (hf : ∀ S, ‖f S‖ ≤ C)
    (h₁ : Measurable fun ω => f (bins E n ω))
    (h₂ : Measurable fun ω => f (prefixBins E n ω)) :
    ‖(∫ ω, f (bins E n ω) ∂ν) - ∫ ω, f (prefixBins E n ω) ∂ν‖ ≤
    ν.real {ω | bins E n ω ≠ prefixBins E n ω} * (2*C) := by
  let A := {ω | f (bins E n ω) ≠ f (prefixBins E n ω)}
  have hA : MeasurableSet A := (measurableSet_eq_fun h₁ h₂).compl
  have hsub : A ⊆ {ω | bins E n ω ≠ prefixBins E n ω} :=
    fun _ hw he => hw (congrArg f he)
  have hI := (integrable_const (μ := ν) C).mono' h₁.aestronglyMeasurable
    (Eventually.of_forall fun _ => hf _)
  have hI' := (integrable_const (μ := ν) C).mono' h₂.aestronglyMeasurable
    (Eventually.of_forall fun _ => hf _)
  rw [← integral_sub hI hI']
  refine (norm_integral_le_of_norm_le ((integrable_const (2*C)).indicator hA) ?_).trans ?_
  · refine Eventually.of_forall fun ω => ?_
    by_cases hw : ω ∈ A
    · rw [Set.indicator_of_mem hw]
      exact (norm_sub_le _ _).trans ((add_le_add (hf _) (hf _)).trans_eq (two_mul C).symm)
    · rw [Set.indicator_of_not_mem hw]
      have he : f (bins E n ω) = f (prefixBins E n ω) := not_not.mp hw
      rw [he, sub_self, norm_zero]
  · rw [integral_indicator_const _ hA, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (measureReal_mono hsub)
      (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hf ∅)))

private theorem local_small (h : UnitRows μ E) (a : ℕ) :
    Tendsto (fun n => μ.real {ω | bins E n ω ≠ prefixBins E n ω} / Model.t n ^ a)
      atTop (𝓝 0) := by
  have ht : Tendsto Model.t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨RankTransfer.mesh_zero,
      (eventually_gt_atTop 0).mono fun _ hn => Model.t_pos hn⟩
  exact (Localization.localization_limit h.scaled a).comp ht

private theorem prefix_comparison (h : UnitRows μ E) (hid : PrefixIdentity μ E L)
    (hL : ∀ᶠ n in atTop, MemLp (fun ω => L n ω - 1) 2 μ)
    (herr : Tendsto (fun n => ∫ ω, (L n ω - 1)^2 ∂μ) atTop (𝓝 0))
    {f : ℕ → Set ℕ → ℝ} {C : ℝ} (hb : ∀ n S, ‖f n S‖ ≤ C) :
    Tendsto (fun n =>
      (∫ ω in size E n, f n (prefixBins E n ω) ∂μ) / μ.real (size E n) -
        ∫ ω, f n (prefixBins E n ω) ∂μ) atTop (𝓝 0) := by
  let F := fun n ω => f n (prefixBins E n ω)
  have hi : ∀ n, MemLp (F n) 2 μ := fun n =>
    MemLp.of_bound (prefix_meas h n (f n)).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hb _ _)
  have hi' : ∀ n, (∫ ω, F n ω ^ 2 ∂μ) ≤ C^2 := by
    intro n
    calc
      _ ≤ ∫ _ω, C^2 ∂μ := by
        refine integral_mono (hi n).integrable_sq (integrable_const _) fun ω => ?_
        have he := pow_le_pow_left₀ (norm_nonneg _) (hb n (prefixBins E n ω)) 2
        rw [Real.norm_eq_abs, sq_abs] at he
        exact he
      _ = _ := by simp
  refine (Likelihood.change_of_mean hL herr (Eventually.of_forall hi)
    (Eventually.of_forall hi')).congr' ?_
  filter_upwards [hid] with n hn
  rw [hn _ ⟨C,hb n⟩]

/-- The two localization errors vanish even after normalization by the size mass. -/
theorem bin_comparison (h : UnitRows μ E)
    (hsize : ∀ᶠ n in atTop, Model.t n ^ 3 ≤ μ.real (size E n))
    (hid : PrefixIdentity μ E L)
    (hL : ∀ᶠ n in atTop, MemLp (fun ω => L n ω - 1) 2 μ)
    (herr : Tendsto (fun n => ∫ ω, (L n ω - 1)^2 ∂μ) atTop (𝓝 0)) :
    BinComparison μ E := by
  rintro f ⟨C,hb⟩ hm
  let D n := {ω | bins E n ω ≠ prefixBins E n ω}
  let F := fun n ω => f n (bins E n ω)
  let G := fun n ω => f n (prefixBins E n ω)
  have hc : 0 ≤ 2*C := mul_nonneg (by norm_num) ((norm_nonneg _).trans (hb 0 ∅))
  have hu : Tendsto (fun n => (∫ ω, F n ω ∂μ) - ∫ ω, G n ω ∂μ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun n => μ.real (D n) * (2*C)) atTop (𝓝 0) := by
      simpa only [pow_zero, div_one, zero_mul] using (local_small h 0).mul_const (2*C)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun n => diff_bound (hb n) (hm n) (prefix_meas h n (f n))) hlim
  have hcnd : Tendsto (fun n =>
      (∫ ω in size E n, F n ω ∂μ) / μ.real (size E n) -
      (∫ ω in size E n, G n ω ∂μ) / μ.real (size E n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim := (local_small h 3).mul_const (2*C)
    rw [zero_mul] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hsize, eventually_gt_atTop 0] with n hn hn'
    have ht := Model.t_pos hn'
    have hs := diff_bound (ν := μ.restrict (size E n)) (hb n) (hm n) (prefix_meas h n (f n))
    have hd : (μ.restrict (size E n)).real (D n) ≤ μ.real (D n) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (Measure.restrict_apply_le _ _)
    rw [← sub_div, norm_div, Real.norm_of_nonneg measureReal_nonneg]
    refine (div_le_div_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_right hd hc))
      measureReal_nonneg).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left measureReal_nonneg (pow_pos ht 3) hn) hc
  have hlim := (hcnd.add (prefix_comparison h hid hL herr hb)).sub hu
  rw [zero_add, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hi : Integrable (fun ω => f n (bins E n ω)) μ :=
    (integrable_const C).mono' (hm n).aestronglyMeasurable (Eventually.of_forall fun _ => hb _ _)
  dsimp only [F,G]
  rw [uniform_integral h hn (f n) hi]
  ring

end Window.BinTransfer
