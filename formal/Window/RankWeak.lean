import Window.RankTransfer
import Window.Localization

/-!
An alternative to a joint coupling with uniform partitions. The only
asymptotic comparison hypothesis is a total-variation test bound on the
sets of occupied positive multiplicities. It involves neither ranks nor
test functions on sequence spaces. The selection of a representative is
made on the original exponential probability space.
-/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BoundedContinuousFunction Classical

namespace Window.RankWeak
open Window.RankTransfer

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : ℕ → Ω → ℝ}
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

def bins (E : ℕ → Ω → ℝ) (n : ℕ) : Ω → Set ℕ :=
  Localization.values (Conditioning.row (Model.t n) (fun j ω => row E ω j))

/-- Uniformly bounded tests are allowed to vary with n. Measurability
    of each geometric test is enough. -/
def BinComparison (μ : Measure Ω) (E : ℕ → Ω → ℝ) : Prop :=
  ∀ f : ℕ → Set ℕ → ℝ, (∃ C : ℝ, ∀ n S, ‖f n S‖ ≤ C) →
    (∀ n, Measurable fun ω => f n (bins E n ω)) →
    Tendsto (fun n =>
      (∑ q : Nat.Partition n, f n (Model.occupied q)) / Fintype.card (Nat.Partition n) -
        ∫ ω, f n (bins E n ω) ∂μ) atTop (𝓝 0)

/-- The inputs of the independent exponential model. -/
structure UnitRows (μ : Measure Ω) (E : ℕ → Ω → ℝ) : Prop where
  meas : ∀ j, Measurable (E j)
  indep : iIndepFun E μ
  tail : ∀ v : ℝ, 0 < v → ∀ j, μ.real {ω | v < E j ω} = Real.exp (-v)

omit [IsProbabilityMeasure μ] in
theorem UnitRows.scaled (h : UnitRows μ E) :
    Extremes.ScaledExponentials μ (fun j ω => row E ω j) :=
  Extremes.of_exponentials h.meas h.indep h.tail

/-- A realizability predicate on the bin set, without requiring a unique partition. -/
def valid (n : ℕ) (S : Set ℕ) : Prop := ∃ q : Nat.Partition n, (Model.occupied q : Set ℕ) = S

def pick (n : ℕ) (S : Set ℕ) : Nat.Partition n :=
  if h : valid n S then h.choose else Classical.arbitrary _

def representative (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := pick n (bins E n ω)

theorem pick_valid {n : ℕ} {S : Set ℕ} (h : valid n S) :
    (Model.occupied (pick n S) : Set ℕ) = S := by
  rw [pick, dif_pos h]
  exact h.choose_spec

omit [Fact (1 ≤ p)] in
theorem pick_rank {n : ℕ} (q : Nat.Partition n) :
    Model.Y p (pick n (Model.occupied q)) = Model.Y p q := by
  have he : Model.occupied (pick n (Model.occupied q)) = Model.occupied q :=
    Finset.coe_injective (pick_valid (show valid n (Model.occupied q) from ⟨q,rfl⟩))
  apply Subtype.ext
  funext j
  change Model.ranked _ j = Model.ranked q j
  simp only [Model.ranked, he]

omit [IsProbabilityMeasure μ] in
theorem bins_eq_meas (h : UnitRows μ E) (n : ℕ) (S : Set ℕ) :
    MeasurableSet {ω | bins E n ω = S} := by
  have hm (m : ℕ) : MeasurableSet {ω | m ∈ bins E n ω} := by
    by_cases hp : 0 < m
    · have he : {ω | m ∈ bins E n ω} =
          ⋃ j, {ω | Conditioning.row (Model.t n) (fun j ω => row E ω j) j ω = m} := by
        ext ω
        simp [bins, Localization.values, hp]
      rw [he]
      exact MeasurableSet.iUnion fun j =>
        (Conditioning.row_measurable h.scaled _ j) (measurableSet_singleton m)
    · simp [bins, Localization.values, hp]
  have he : {ω | bins E n ω = S} = ⋂ m, {ω | m ∈ bins E n ω ↔ m ∈ S} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter]
    exact Set.ext_iff
  rw [he]
  refine MeasurableSet.iInter fun m => ?_
  by_cases hS : m ∈ S
  · simpa only [hS, iff_true] using hm m
  · simpa only [hS, iff_false] using (hm m).compl

omit [IsProbabilityMeasure μ] in
theorem valid_meas (h : UnitRows μ E) (n : ℕ) :
    MeasurableSet {ω | valid n (bins E n ω)} := by
  have he : {ω | valid n (bins E n ω)} =
      ⋃ q : Nat.Partition n, {ω | bins E n ω = (Model.occupied q : Set ℕ)} := by
    ext ω
    simp only [valid, mem_setOf_eq, mem_iUnion, eq_comm]
  rw [he]
  exact MeasurableSet.iUnion fun _ => bins_eq_meas h n _

omit [IsProbabilityMeasure μ] in
theorem repr_meas (h : UnitRows μ E) (n : ℕ) (q : Nat.Partition n) :
    MeasurableSet {ω | representative E n ω = q} := by
  let U := ⋃ a : Nat.Partition n, ⋃ (_ : pick n (Model.occupied a) = q),
    {ω | bins E n ω = (Model.occupied a : Set ℕ)}
  have hU : MeasurableSet U := MeasurableSet.iUnion fun a =>
    MeasurableSet.iUnion fun _ => bins_eq_meas h n _
  have he : {ω | representative E n ω = q} =
      U ∪ ({ω | valid n (bins E n ω)}ᶜ ∩ { _ω : Ω | Classical.arbitrary (Nat.Partition n) = q}) := by
    ext ω
    by_cases hv : valid n (bins E n ω)
    · obtain ⟨a,ha⟩ := hv
      constructor
      · intro hw
        refine Or.inl (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨?_, ha.symm⟩⟩)
        rw [ha]
        exact hw
      · intro hw
        rcases hw with hw|hw
        · obtain ⟨b,hb⟩ := mem_iUnion.mp hw
          obtain ⟨hbe, hb⟩ := mem_iUnion.mp hb
          change bins E n ω = _ at hb
          change pick n (bins E n ω) = q
          rw [hb, hbe]
        · exact (hw.1 ⟨a,ha⟩).elim
    · have hn : ω ∉ U := by
        intro hw
        obtain ⟨b,hb⟩ := mem_iUnion.mp hw
        obtain ⟨_,he⟩ := mem_iUnion.mp hb
        exact hv ⟨b, Eq.symm he⟩
      simp [representative, pick, hv, hn]
  rw [he]
  refine hU.union ((valid_meas h n).compl.inter ?_)
  by_cases heq : Classical.arbitrary (Nat.Partition n) = q <;> simp [heq]

omit [IsProbabilityMeasure μ] in
theorem repr_strong (h : UnitRows μ E) (n : ℕ) {A : Type*} [NormedAddCommGroup A]
    (f : Nat.Partition n → A) :
    StronglyMeasurable (fun ω => f (representative E n ω)) := by
  have he : (fun ω => f (representative E n ω)) =
      fun ω => ∑ q : Nat.Partition n, {w | representative E n w = q}.indicator
        (fun _ => f q) ω := by
    funext ω
    simp [Set.indicator_apply]
  rw [he]
  exact Finset.stronglyMeasurable_sum _ (fun q _ =>
    stronglyMeasurable_const.indicator (repr_meas h n q))

omit [IsProbabilityMeasure μ] in
/-- A uniform partition always realizes its own occupied set. The geometric
    model therefore has a realizable set with probability tending to one. -/
theorem realization (h : UnitRows μ E) (htv : BinComparison μ E) :
    Tendsto (fun n => μ.real {ω | ¬ valid n (bins E n ω)}) atTop (𝓝 0) := by
  let f (n : ℕ) (S : Set ℕ) := if valid n S then (0:ℝ) else 1
  have hbound : ∃ C : ℝ, ∀ n S, ‖f n S‖ ≤ C := by
    refine ⟨1, fun n S => ?_⟩
    unfold f
    split <;> simp
  have hm : ∀ n, Measurable fun ω => f n (bins E n ω) := fun n =>
    Measurable.ite (valid_meas h n) measurable_const measurable_const
  have hu : ∀ n (q : Nat.Partition n), f n (Model.occupied q) = 0 :=
    fun n q => if_pos (show valid n (Model.occupied q) from ⟨q,rfl⟩)
  have hl := (htv f hbound hm).neg
  rw [neg_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  have he : (fun ω => f n (bins E n ω)) =
      {ω | ¬ valid n (bins E n ω)}.indicator (fun _ => (1:ℝ)) := by
    funext ω
    simp [f, Set.indicator_apply]
  simp only [hu, Finset.sum_const_zero, zero_div, zero_sub, neg_neg]
  rw [he, integral_indicator_const _ (show MeasurableSet {ω | ¬ valid n (bins E n ω)}
    from (valid_meas h n).compl), smul_eq_mul, mul_one]

private def initial (E : ℕ → Ω → ℝ) (n : ℕ) : Ω → Set ℕ :=
  Localization.firstValues (Conditioning.row (Model.t n) (fun j ω => row E ω j)) (J n)

/-- Combining localization with the indicator test, the chosen representative
    has exactly the first J occupied positive bins with high probability. -/
theorem match_limit (h : UnitRows μ E) (htv : BinComparison μ E) :
    Tendsto (fun n => μ.real {ω | ¬ Matching (representative E n ω) (row E ω)})
      atTop (𝓝 0) := by
  have ht : Tendsto Model.t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨mesh_zero, (eventually_gt_atTop 0).mono fun _ hn => Model.t_pos hn⟩
  have hl : Tendsto (fun n => μ.real {ω | bins E n ω ≠ initial E n ω}) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_zero, div_one] using
      (Localization.localization_limit h.scaled 0).comp ht
  have hlim := (realization h htv).add hl
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => measureReal_nonneg) ?_
  intro n
  refine le_trans ?_ (measureReal_union_le {ω | ¬ valid n (bins E n ω)}
    {ω | bins E n ω ≠ initial E n ω})
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hm
  by_cases hv : valid n (bins E n ω)
  · right
    intro he
    apply hm
    intro m hpos
    have hh : (Model.occupied (representative E n ω) : Set ℕ) = initial E n ω :=
      (pick_valid hv).trans he
    change m ∈ (Model.occupied (representative E n ω) : Set ℕ) ↔ _
    rw [hh]
    exact and_iff_right hpos
  · exact Or.inl hv

/-- A selection along which the high-probability agreement holds eventually
    almost surely. This is an application of the first Borel–Cantelli lemma. -/
private theorem selection (h : UnitRows μ E) (htv : BinComparison μ E)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) :
    ∃ v : ℕ → ℕ, Tendsto v atTop atTop ∧
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
        Matching (representative E (u (v n)) ω) (row E ω) := by
  let bad (k : ℕ) := {ω | ¬ Matching (representative E k ω) (row E ω)}
  have hlim : Tendsto (fun i => μ.real (bad (u i))) atTop (𝓝 0) := (match_limit h htv).comp hu
  have hsel : ∀ n : ℕ, ∃ m, n ≤ m ∧ μ.real (bad (u m)) ≤ (1/2 : ℝ)^n := by
    intro n
    exact ((eventually_ge_atTop n).and
      ((hlim.eventually_lt_const (pow_pos (by norm_num : (0:ℝ) < 1/2) n)).mono
        (fun _ hm => hm.le))).exists
  choose v hv hv' using hsel
  refine ⟨v, tendsto_atTop_mono hv tendsto_id, ?_⟩
  have hsum := Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hv'
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hfinite : (∑' n, μ (bad (u (v n)))) ≠ ⊤ := by
    have heq := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsum
    have hchange : (∑' n, μ (bad (u (v n)))) =
        ∑' n, ENNReal.ofReal (μ.real (bad (u (v n)))) :=
      tsum_congr fun n => (ofReal_measureReal (measure_ne_top μ _)).symm
    rw [hchange, ← heq]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_not_mem (μ := μ) (s := fun n => bad (u (v n))) hfinite] with ω hω
  exact hω.mono (fun _ hh => not_not.mp hh)

omit [Fact (1 ≤ p)] in
private theorem regular_sample (hp : p ≠ ⊤) (hp' : 1 < p) (h : UnitRows μ E) :
    ∀ᵐ ω ∂μ, Memℓp (row E ω) p ∧ (∀ j, 0 < row E ω j) ∧
      Function.Injective (row E ω) := by
  have hreal : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mpr hp'
  filter_upwards [Extremes.lp_ae h.scaled hreal, Extremes.positive_ae h.scaled,
    Extremes.no_ties h.scaled] with ω hm hpos hi
  exact ⟨memℓp_gen hm, hpos, hi⟩

theorem repr_convergence (hp : p ≠ ⊤) (hp' : 1 < p)
    (h : UnitRows μ E) (htv : BinComparison μ E) (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) :
    ∃ v : ℕ → ℕ, ∀ᵐ ω ∂μ, Tendsto (fun n => Model.Y p (representative E (u (v n)) ω))
      atTop (𝓝 (raw hp E ω)) := by
  obtain ⟨v,hv,ha⟩ := selection h htv u hu
  refine ⟨v, ?_⟩
  filter_upwards [ha, regular_sample hp hp' h] with ω hω hg
  exact sample_convergence hp (hu.comp hv) ω hg.1 hg.2.1 hg.2.2 hω

/-- The geometric representative converges in law. It need not have the
    uniform partition distribution. -/
theorem geometric_test_limit (hp : p ≠ ⊤) (hp' : 1 < p)
    (h : UnitRows μ E) (htv : BinComparison μ E) (φ : Vague.Seq p →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, φ (Model.Y p (representative E n ω)) ∂μ)
      atTop (𝓝 (∫ ω, φ (raw hp E ω) ∂μ)) := by
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨v,hv⟩ := repr_convergence hp hp' h htv u hu
  refine ⟨v, ?_⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
  · exact fun n => (repr_strong h (u (v n)) (fun q => φ (Model.Y p q))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => Eventually.of_forall fun _ => φ.norm_coe_le_norm _
  · filter_upwards [hv] with ω hω
    exact (φ.continuous.tendsto _).comp hω

/-- The second use of the bin discrepancy transfers the bounded test to
    actual uniform partitions. Sorting ignores the representative choice. -/
theorem weak_of_bin_comparison (hp : p ≠ ⊤) (hp' : 1 < p)
    (h : UnitRows μ E) (htv : BinComparison μ E) :
    Targets.Weak (fun _ q => Model.Y p q) μ (raw hp E) := by
  intro φ
  let f := fun n S => φ (Model.Y p (pick n S))
  have hbound : ∃ C : ℝ, ∀ n S, ‖f n S‖ ≤ C := ⟨‖φ‖, fun _ _ => φ.norm_coe_le_norm _⟩
  have hm : ∀ n, Measurable fun ω => f n (bins E n ω) :=
    fun n => (repr_strong h n (fun q => φ (Model.Y p q))).measurable
  have he : ∀ n (q : Nat.Partition n), f n (Model.occupied q) = φ (Model.Y p q) :=
    fun n q => congrArg φ (pick_rank q)
  have hd := htv f hbound hm
  simp_rw [he] at hd
  have hh := hd.add (geometric_test_limit hp hp' h htv φ)
  rw [zero_add] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  exact sub_add_cancel _ _

local instance (p : ℝ≥0∞) [Fact (1 ≤ p)] : MeasurableSpace (Vague.Seq p) :=
  borel (Vague.Seq p)
local instance (p : ℝ≥0∞) [Fact (1 ≤ p)] : BorelSpace (Vague.Seq p) := ⟨rfl⟩

/-- No coupling of the exponential sample with uniform partitions is required. -/
theorem ranked_of_bin_comparison (hp : p ≠ ⊤) (hp' : 1 < p)
    (h : UnitRows μ E) (htv : BinComparison μ E) :
    Targets.RankedLimit p := by
  obtain ⟨v,hv⟩ := repr_convergence hp hp' h htv id tendsto_id
  have hm : AEStronglyMeasurable (raw hp E) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n ω => Model.Y p (representative E (v n) ω))
      (fun n => (repr_strong h (v n) (Model.Y p)).aestronglyMeasurable) hv
  refine ⟨Ω, inferInstance, μ, inferInstance, hm.mk _, ?_, ?_⟩
  · refine ⟨hm.stronglyMeasurable_mk.measurable, E, h.meas, h.indep, h.tail, ?_⟩
    filter_upwards [hm.ae_eq_mk, regular_sample hp hp' h] with ω he hg
    rw [← he, raw, dif_pos hg.1]
    exact sorted_perm hp (⟨row E ω, hg.1⟩ : Vague.Seq p) hg.2.1 hg.2.2
  · intro φ
    have heq : (∫ ω, φ (hm.mk _ ω) ∂μ) = ∫ ω, φ (raw hp E ω) ∂μ :=
      integral_congr_ae (hm.ae_eq_mk.mono fun _ he => congrArg φ he.symm)
    rw [heq]
    exact weak_of_bin_comparison hp hp' h htv φ

theorem points_of_bin_comparison (hp : p ≠ ⊤) (hp' : 1 < p)
    (h : UnitRows μ E) (htv : BinComparison μ E) :
    Targets.PointLimit p hp :=
  Targets.points_of_ranked hp (ranked_of_bin_comparison hp hp' h htv)

end Window.RankWeak
