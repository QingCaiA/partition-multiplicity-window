import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
The deterministic passage in §4, and its continuous mapping consequence for laws.

We use genuine Borel measures on the positive real half-line. Their vague topology
is the initial topology for integration against all compactly supported continuous
real functions. Each occurrence of a positive coordinate contributes a Dirac mass.
The general map works for arbitrary signed sequences, ignoring nonpositive
coordinates, and for p = 1. The second part proves the pathwise convergence
for the rounded, deduplicated and sorted coordinates in the paper.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology CompactlySupported
namespace Window.Vague

abbrev Ray := Set.Ioi (0 : ℝ)
abbrev Test := C_c(Ray, ℝ)
abbrev Seq (p : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) p


/-- Locally finite Borel measures, with the topology specified below. -/
structure VagueMeasure where
  val : Measure Ray
  finite : IsLocallyFiniteMeasure val

/-- The family of all compact continuous tests. -/
def responses (μ : VagueMeasure) (f : Test) : ℝ := ∫ r, f r ∂μ.val

instance : TopologicalSpace VagueMeasure :=
  TopologicalSpace.induced responses inferInstance

instance : MeasurableSpace VagueMeasure := borel VagueMeasure
instance : BorelSpace VagueMeasure := ⟨rfl⟩

/-- The zero extension implements the convention on discarded coordinates. -/
def extendZero (f : Test) (x : ℝ) : ℝ :=
  if h : 0 < x then f ⟨x, h⟩ else 0

theorem vanish_near_zero (f : Test) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, x < a → extendZero f x = 0 := by
  have hc : IsCompact (tsupport (f : Ray → ℝ)) := f.hasCompactSupport
  obtain ⟨a, ha, hmin⟩ : ∃ a : ℝ, 0 < a ∧ ∀ y ∈ tsupport (f : Ray → ℝ), a ≤ y.val := by
    by_cases h : (tsupport (f : Ray → ℝ)).Nonempty
    · obtain ⟨y, hy, hbest⟩ := hc.exists_isMinOn h
        (continuous_subtype_val : Continuous (fun r : Ray => r.val)).continuousOn
      exact ⟨y.val, y.property, fun _ hz => hbest hz⟩
    · exact ⟨1, zero_lt_one, fun y hy => (h ⟨y, hy⟩).elim⟩
  refine ⟨a, ha, fun x hx => ?_⟩
  unfold extendZero
  split
  · apply image_eq_zero_of_nmem_tsupport
    intro h
    exact (not_le_of_gt hx) (hmin _ h)
  · rfl

theorem continuous_extendZero (f : Test) : Continuous (extendZero f) := by
  have ht : ContinuousOn (extendZero f) (Ioi (0 : ℝ)) := by
    rw [continuousOn_iff_continuous_restrict]
    have he : (Ioi (0 : ℝ)).restrict (extendZero f) = (f : Ray → ℝ) := by
      funext r
      exact dif_pos r.property
    rw [he]
    exact map_continuous f
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : 0 < x
  · exact ht.continuousAt (isOpen_Ioi.mem_nhds hx)
  obtain ⟨a, ha, h⟩ := vanish_near_zero f
  have hxa : x < a := lt_of_le_of_lt (not_lt.mp hx) ha
  exact (continuousAt_const (y := (0 : ℝ))).congr
    ((eventually_lt_nhds hxa).mono (fun y hy => (h y hy).symm))

/-- A single atom. A zero padding coordinate and any negative value are ignored. -/
def atom (x : ℝ) : Measure Ray :=
  if h : 0 < x then Measure.dirac ⟨x, h⟩ else 0

theorem atom_integral (f : Test) (x : ℝ) :
    (∫ r, f r ∂atom x) = extendZero f x := by
  unfold atom extendZero
  split
  · exact integral_dirac _ _
  · simp

variable {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]

/-- Since p is finite, only finitely many coordinates exceed any fixed threshold. -/
theorem small_tail (hp : p ≠ ⊤) (x : Seq p) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ j ≥ N, ‖x j‖ < a := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos
    (zero_lt_one.trans_le hp1.out).ne' hp
  have h := ((lp.memℓp x).summable hpos).tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (h.eventually_lt_const (Real.rpow_pos_of_pos ha p.toReal))
  exact ⟨N, fun j hj =>
    (Real.rpow_lt_rpow_iff (norm_nonneg _) ha.le hpos).mp (hN j hj)⟩


/-- Any interval bounded away from zero has finite mass. -/
theorem finite_high (hp : p ≠ ⊤) (x : Seq p) {a : ℝ} (ha : 0 < a) :
    Measure.sum (fun j => atom (x j)) {r | a < r.val} < ⊤ := by
  obtain ⟨N, hN⟩ := small_tail hp x ha
  rw [Measure.sum_apply_of_countable, tsum_eq_sum (s := Finset.range N)]
  · refine ENNReal.sum_lt_top.mpr fun j _ => ?_
    unfold atom
    split
    · exact measure_lt_top _ _
    · simp
  · intro j hj
    have h : x j < a := lt_of_le_of_lt (le_abs_self _) (hN j
      (le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))))
    unfold atom
    split
    · rw [Measure.dirac_apply]
      apply Set.indicator_of_not_mem
      intro h'
      exact h.asymm h'
    · simp

/-- The point measure belonging to the sequence. -/
def points (hp : p ≠ ⊤) (x : Seq p) : VagueMeasure where
  val := Measure.sum fun j => atom (x j)
  finite := by
    refine ⟨fun r => ?_⟩
    have hpos : 0 < r.val := r.property
    refine ⟨{s | r.val / 2 < s.val}, ?_, finite_high hp x (half_pos hpos)⟩
    exact (isOpen_lt continuous_const continuous_subtype_val).mem_nhds (half_lt_self hpos)

/-- Integration against the point measure equals the coordinate series. -/
theorem responses_points (hp : p ≠ ⊤) (x : Seq p) (f : Test) :
    responses (points hp x) f = ∑' j, extendZero f (x j) := by
  letI : IsLocallyFiniteMeasure (Measure.sum fun j => atom (x j)) := (points hp x).finite
  have hi : Integrable f (Measure.sum fun j => atom (x j)) :=
    (map_continuous f).integrable_of_hasCompactSupport f.hasCompactSupport
  exact (integral_sum_measure hi).trans (tsum_congr fun j => atom_integral f (x j))

/-- One cutoff works for all nearby sequences, even if they have infinitely many
    positive coordinates converging to zero. -/
theorem locally_finite_sum (hp : p ≠ ⊤) (x : Seq p) (f : Test) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x,
      responses (points hp y) f = ∑ j ∈ Finset.range N, extendZero f (y j) := by
  obtain ⟨a, ha, hzero⟩ := vanish_near_zero f
  obtain ⟨N, hN⟩ := small_tail hp x (half_pos ha)
  refine ⟨N, Metric.eventually_nhds_iff.mpr ⟨a / 2, half_pos ha, ?_⟩⟩
  intro y hy
  rw [responses_points]
  refine tsum_eq_sum fun j hj => hzero _ ?_
  have h₁ := hN j (le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))
  have h₂ : ‖y j - x j‖ ≤ ‖y - x‖ :=
    lp.norm_apply_le_norm (zero_lt_one.trans_le hp1.out).ne' (y - x) j
  rw [dist_eq_norm] at hy
  have h₃ := norm_sub_norm_le (y j) (x j)
  have h₄ : y j ≤ ‖y j‖ := le_abs_self _
  linarith

theorem continuous_responses_points (hp : p ≠ ⊤) (f : Test) :
    Continuous (fun x : Seq p => responses (points hp x) f) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨N, hN⟩ := locally_finite_sum hp x f
  have hcoe : Continuous (fun y : Seq p => (y : ℕ → ℝ)) :=
    lp.uniformContinuous_coe.continuous
  have hfin : Continuous
      (fun y : Seq p => ∑ j ∈ Finset.range N, extendZero f (y j)) :=
    continuous_finset_sum _ fun j _ =>
      (continuous_extendZero f).comp ((continuous_apply j).comp hcoe)
  exact hfin.continuousAt.congr (hN.mono (fun _ h => h.symm))

/-- Vague continuity for every finite exponent p ≥ 1. -/
theorem continuous_points (hp : p ≠ ⊤) :
    Continuous (points hp : Seq p → VagueMeasure) :=
  continuous_induced_rng.mpr (continuous_pi fun f => continuous_responses_points hp f)

/-- Weak convergence of sequence laws implies weak convergence of their point-measure
    laws, with the latter space equipped with the vague topology. -/
theorem tendsto_laws (hp : p ≠ ⊤) [MeasurableSpace (Seq p)] [OpensMeasurableSpace (Seq p)]
    {ι : Type*} {l : Filter ι} (μ : ι → ProbabilityMeasure (Seq p))
    (ν : ProbabilityMeasure (Seq p)) (h : Tendsto μ l (𝓝 ν)) :
    Tendsto (fun i => (μ i).map (continuous_points hp).measurable.aemeasurable) l
      (𝓝 (ν.map (continuous_points hp).measurable.aemeasurable)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν h (continuous_points hp)

/-! ### Explicit floor coupling and elimination of repeated values

The input x in §4 has x j = E (j+1)/(j+1). For each positive mesh t and
cutoff J the following list keeps precisely the first occurrence of every
positive value among the first J rows, with zeros elsewhere. It stays in row
order. Its point measure is independent of the presentation order.
-/

/-- The scaled integer part of a nonnegative coordinate. -/
def rounded (t x : ℝ) : ℝ := (⌊x / t⌋₊ : ℝ) * t

theorem rounded_bounds {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    0 ≤ rounded t x ∧ rounded t x ≤ x ∧ x - t ≤ rounded t x := by
  have h₁ := Nat.floor_le (div_nonneg hx ht.le)
  have h₂ := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (x / t))
  rw [add_mul, one_mul] at h₂
  exact ⟨mul_nonneg (Nat.cast_nonneg _) ht.le, (le_div_iff₀ ht).mp h₁,
    sub_le_iff_le_add.mpr h₂.le⟩

theorem tendsto_rounded {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => rounded (t n) x) atTop (𝓝 x) := by
  have lo : Tendsto (fun n => x - t n) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub ht0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds
    (fun n => (rounded_bounds (ht n) hx).2.2)
    (fun n => (rounded_bounds (ht n) hx).2.1)

/-- Keep the first row of each bin and set the others to zero. -/
def distinctRow (J : ℕ) (t : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < J ∧ ∀ i ∈ Finset.range j, rounded t (x i) ≠ rounded t (x j)
  then rounded t (x j) else 0

theorem distinctRow_bounds {t : ℝ} (ht : 0 < t) {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    (J j : ℕ) :
    0 ≤ distinctRow J t x j ∧ distinctRow J t x j ≤ x j := by
  unfold distinctRow
  split
  · exact ⟨(rounded_bounds ht (hx j)).1, (rounded_bounds ht (hx j)).2.1⟩
  · exact ⟨le_rfl, hx j⟩

theorem distinctRow_nonzero {J j : ℕ} {t : ℝ} {x : ℕ → ℝ}
    (h : distinctRow J t x j ≠ 0) :
    j < J ∧ distinctRow J t x j = rounded t (x j) ∧
      ∀ i ∈ Finset.range j, rounded t (x i) ≠ rounded t (x j) := by
  unfold distinctRow at h ⊢
  split
  · rename_i ht
    exact ⟨ht.1, rfl, ht.2⟩
  · rename_i hf
    exact (h (if_neg hf)).elim

/-- Every positive rounded value of the finite list occurs exactly once. -/
theorem distinctRow_exact {J : ℕ} {t : ℝ} {x : ℕ → ℝ} {v : ℝ} (hv : 0 < v) :
    (∃! j, distinctRow J t x j = v) ↔ ∃ j, j < J ∧ rounded t (x j) = v := by
  constructor
  · rintro ⟨j, hj, _⟩
    have h := distinctRow_nonzero (hj.trans_ne hv.ne')
    exact ⟨j, h.1, h.2.1.symm.trans hj⟩
  · intro h
    classical
    let j := Nat.find h
    have hj : j < J ∧ rounded t (x j) = v := Nat.find_spec h
    have hfirst : ∀ i ∈ Finset.range j, rounded t (x i) ≠ rounded t (x j) := by
      intro i hi heq
      have hij := Finset.mem_range.mp hi
      exact Nat.find_min h hij ⟨hij.trans hj.1, heq.trans hj.2⟩
    refine ⟨j, ?_, ?_⟩
    · change distinctRow J t x j = v
      unfold distinctRow
      rw [if_pos ⟨hj.1, hfirst⟩, hj.2]
    · intro i hi
      have hi' := distinctRow_nonzero (hi.trans_ne hv.ne')
      have hi'' := hi'.2.1.symm.trans hi
      have hji : j ≤ i := Nat.find_min' h ⟨hi'.1, hi''⟩
      exact le_antisymm (le_of_not_gt fun hlt =>
        hi'.2.2 j (Finset.mem_range.mpr hlt) (hj.2.trans hi''.symm)) hji

theorem tendsto_distinctRow {J : ℕ → ℕ} {t : ℕ → ℝ} (hJ : Tendsto J atTop atTop)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (hne : Function.Injective x) (j : ℕ) :
    Tendsto (fun n => distinctRow (J n) (t n) x j) atTop (𝓝 (x j)) := by
  have hrow := fun i => tendsto_rounded ht ht0 (hx i)
  have hsep : ∀ᶠ n in atTop, ∀ i ∈ Finset.range j,
      rounded (t n) (x i) ≠ rounded (t n) (x j) := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    have hij := hne.ne (Finset.mem_range.mp hi).ne
    have h' := ((hrow i).sub (hrow j)).eventually_ne (sub_ne_zero.mpr hij)
    exact h'.mono (fun _ h => sub_ne_zero.mp h)
  refine (hrow j).congr' ?_
  filter_upwards [hJ.eventually (eventually_gt_atTop j), hsep] with n hn hdiff
  exact (if_pos ⟨hn, hdiff⟩).symm

/-- A dominated nonnegative row family, with no assumption on its ordering. -/
def dominated (hp : p ≠ ⊤) (x : Seq p) (y : ℕ → ℝ) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ x j) :
    Seq p := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1.out).ne' hp
  refine ⟨y, memℓp_gen (Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    ?_ ((lp.memℓp x).summable hpos))⟩
  intro j
  apply Real.rpow_le_rpow (norm_nonneg _) _ hpos.le
  exact (Real.norm_of_nonneg (hy j).1).trans_le ((hy j).2.trans (le_abs_self _))

/-- Dominated coordinate convergence in finite-exponent ℓp. -/
theorem dominated_limit (hp : p ≠ ⊤) (x : Seq p) (y : ℕ → ℕ → ℝ)
    (hy : ∀ n j, 0 ≤ y n j ∧ y n j ≤ x j)
    (hlim : ∀ j, Tendsto (fun n => y n j) atTop (𝓝 (x j))) :
    Tendsto (fun n => dominated hp x (y n) (hy n)) atTop (𝓝 x) := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1.out).ne' hp
  let z := fun n => dominated hp x (y n) (hy n)
  have ht : Tendsto (fun n => ‖z n - x‖ ^ p.toReal) atTop (𝓝 0) := by
    simp_rw [lp.norm_rpow_eq_tsum hpos]
    have h := tendsto_tsum_of_dominated_convergence
      (f := fun n j => ‖(z n - x) j‖ ^ p.toReal) (g := fun _ => (0 : ℝ))
      (𝓕 := atTop) ((lp.memℓp x).summable hpos)
    rw [tsum_zero] at h
    refine h (fun j => ?_) (Eventually.of_forall fun n j => ?_)
    · change Tendsto (fun n => ‖y n j - x j‖ ^ p.toReal) atTop (𝓝 0)
      have hi := ((hlim j).sub (tendsto_const_nhds (x := x j))).norm.rpow_const
        (Or.inr hpos.le)
      simpa only [sub_self, norm_zero, Real.zero_rpow hpos.ne'] using hi
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      apply Real.rpow_le_rpow (norm_nonneg _) _ hpos.le
      change ‖y n j - x j‖ ≤ ‖x j‖
      rw [norm_sub_rev, Real.norm_of_nonneg (sub_nonneg.mpr (hy n j).2)]
      exact (sub_le_self _ (hy n j).1).trans (le_abs_self _)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually_lt_const (Real.rpow_pos_of_pos hε p.toReal)] with n hn
  rw [dist_eq_norm]
  exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hpos).mp hn

/-- Pathwise convergence of the rounded rows after eliminating repetitions. -/
theorem coupled_limit (hp : p ≠ ⊤) {J : ℕ → ℕ} {t : ℕ → ℝ}
    (hJ : Tendsto J atTop atTop) (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (x : Seq p) (hx : ∀ j, 0 ≤ x j) (hne : Function.Injective (x : ℕ → ℝ)) :
    Tendsto (fun n => dominated hp x (distinctRow (J n) (t n) x)
      (distinctRow_bounds (ht n) hx (J n))) atTop (𝓝 x) :=
  dominated_limit hp x _ _ (tendsto_distinctRow hJ ht ht0 hx hne)

/-! ### Ranking via finite upper level sets -/

def upper (x : ℕ → ℝ) (v : ℝ) : Set ℕ := {j | v < x j}

def rank (x : ℕ → ℝ) (j : ℕ) := (upper x (x j)).ncard

def noTies (x : ℕ → ℝ) := Set.InjOn x {j | 0 < x j}

open Classical in
def sorted (x : ℕ → ℝ) (r : ℕ) : ℝ :=
  if h : ∃ j, 0 < x j ∧ rank x j = r then x h.choose else 0

theorem sorted_nonneg (x : ℕ → ℝ) (r : ℕ) : 0 ≤ sorted x r := by
  unfold sorted
  split
  · rename_i h
    exact h.choose_spec.1.le
  · exact le_rfl

theorem finite_upper (hp : p ≠ ⊤) (x : Seq p) {v : ℝ} (hv : 0 < v) :
    (upper x v).Finite := by
  obtain ⟨N, hN⟩ := small_tail hp x hv
  refine (Finset.range N).finite_toSet.subset fun j hj => Finset.mem_range.mpr ?_
  apply lt_of_not_ge
  intro hn
  exact (not_le_of_gt (hN j hn)) ((show v < x j from hj).le.trans (le_abs_self _))

theorem rank_lt (hp : p ≠ ⊤) (x : Seq p) {v : ℝ} (hv : 0 < v)
    {j : ℕ} (hj : v < x j) : rank x j < (upper x v).ncard := by
  apply Set.ncard_lt_ncard _ (finite_upper hp x hv)
  exact ⟨fun _ hi => hj.trans hi, fun h => lt_irrefl (x j) (h hj)⟩

theorem rank_inj (hp : p ≠ ⊤) (x : Seq p) (ht : noTies x)
    {i j : ℕ} (hi : 0 < x i) (hj : 0 < x j) (heq : rank x i = rank x j) : i = j := by
  apply ht hi hj
  rcases lt_trichotomy (x i) (x j) with h|h|h
  · exact ((rank_lt hp x hi h).ne heq.symm).elim
  · exact h
  · exact ((rank_lt hp x hj h).ne heq).elim

theorem sorted_at_rank (hp : p ≠ ⊤) (x : Seq p) (ht : noTies x)
    {i : ℕ} (hi : 0 < x i) : sorted x (rank x i) = x i := by
  have h : ∃ j, 0 < x j ∧ rank x j = rank x i := ⟨i, hi, rfl⟩
  unfold sorted
  rw [dif_pos h]
  exact congrArg (x : ℕ → ℝ) (rank_inj hp x ht h.choose_spec.1 hi h.choose_spec.2)

theorem lt_sorted_iff (hp : p ≠ ⊤) (x : Seq p) (ht : noTies x)
    {v : ℝ} (hv : 0 < v) (r : ℕ) :
    v < sorted x r ↔ r < (upper x v).ncard := by
  constructor
  · unfold sorted
    split
    · rename_i h
      intro hh
      exact h.choose_spec.2 ▸ rank_lt hp x hv hh
    · exact fun h => ((not_lt_of_ge hv.le) h).elim
  · intro hr
    let S := upper x v
    let T := Finset.range S.ncard
    have hinj : Set.InjOn (rank x) S :=
      fun _ hi _ hj => rank_inj hp x ht (hv.trans hi) (hv.trans hj)
    have he : rank x '' S = (T : Set ℕ) := by
      apply Set.eq_of_subset_of_ncard_le _ _ T.finite_toSet
      · rintro _ ⟨j, hj, rfl⟩
        exact Finset.mem_range.mpr (rank_lt hp x hv hj)
      · simp only [Set.ncard_image_of_injOn hinj, Set.ncard_coe_Finset, T, Finset.card_range, le_refl]
    have hr' : r ∈ rank x '' S := he.symm ▸ (show r ∈ (T : Set ℕ) from Finset.mem_range.mpr hr)
    obtain ⟨j, hj, rfl⟩ := hr'
    rw [sorted_at_rank hp x ht (hv.trans hj)]
    exact hj


theorem sorted_antitone (hp : p ≠ ⊤) (x : Seq p) (ht : noTies x) :
    Antitone (sorted x) := by
  intro r s hrs
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  have hpos := (sorted_nonneg x r).trans_lt ha
  have hs := (lt_sorted_iff hp x ht hpos s).mp ha'
  exact ha.asymm ((lt_sorted_iff hp x ht hpos r).mpr (hrs.trans_lt hs))

theorem sorted_le (hp : p ≠ ⊤) {x y : Seq p} (hx : noTies x) (hy : noTies y)
    (hle : ∀ i, y i ≤ x i) (r : ℕ) : sorted y r ≤ sorted x r := by
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  have hpos := (sorted_nonneg x r).trans_lt ha
  have hs := (lt_sorted_iff hp y hy hpos r).mp ha'
  have hsub : upper y a ⊆ upper x a := fun i hi => lt_of_lt_of_le hi (hle i)
  exact ha.asymm ((lt_sorted_iff hp x hx hpos r).mpr
    (hs.trans_le (Set.ncard_le_ncard hsub (finite_upper hp x hpos))))

open Classical in
def selectedIndex (x : ℕ → ℝ) (r : ℕ) : ℕ :=
  if h : ∃ j, 0 < x j ∧ rank x j = r then h.choose else 0

theorem selectedIndex_spec {x : ℕ → ℝ} {r : ℕ} (hr : 0 < sorted x r) :
    rank x (selectedIndex x r) = r ∧ x (selectedIndex x r) = sorted x r := by
  unfold sorted at hr ⊢
  unfold selectedIndex
  split
  · rename_i h
    exact ⟨h.choose_spec.2, rfl⟩
  · rename_i hf
    rw [dif_neg hf] at hr
    exact (lt_irrefl _ hr).elim

/-- Decreasing rearrangement of the positive coordinates, padded by zeros. -/
def ranked (hp : p ≠ ⊤) (x : Seq p) : Seq p := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1.out).ne' hp
  refine ⟨sorted x, memℓp_gen' (C := ‖x‖ ^ p.toReal) ?_⟩
  intro s
  let T := s.filter (fun r => 0 < sorted x r)
  have hT : ∀ i ∈ T, 0 < sorted x i := fun _ hi => (Finset.mem_filter.mp hi).2
  have hinj : ∀ i ∈ T, ∀ j ∈ T, selectedIndex x i = selectedIndex x j → i = j := by
    intro i hi j hj he
    exact (selectedIndex_spec (hT i hi)).1.symm.trans
      ((congrArg (rank x) he).trans (selectedIndex_spec (hT j hj)).1)
  have hbound := lp.sum_rpow_le_norm_rpow hpos x (T.image (selectedIndex x))
  rw [Finset.sum_image hinj] at hbound
  calc
    _ = ∑ i ∈ T, ‖sorted x i‖ ^ p.toReal := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hni
      have h0 : sorted x i = 0 := le_antisymm
        (le_of_not_gt fun h => hni (Finset.mem_filter.mpr ⟨hi,h⟩)) (sorted_nonneg x i)
      rw [h0, norm_zero, Real.zero_rpow hpos.ne']
    _ = ∑ i ∈ T, ‖x (selectedIndex x i)‖ ^ p.toReal :=
      Finset.sum_congr rfl (fun i hi => by rw [(selectedIndex_spec (hT i hi)).2])
    _ ≤ _ := hbound

/-- When no positive values coincide, ordering the rows preserves convergence
    under coordinatewise domination. The domination is proved after sorting. -/
theorem ranked_limit (hp : p ≠ ⊤) (x : Seq p) (y : ℕ → Seq p)
    (hx : noTies x) (hy : ∀ n, noTies (y n))
    (hle : ∀ n j, y n j ≤ x j)
    (hlim : ∀ j, Tendsto (fun n => y n j) atTop (𝓝 (x j))) :
    Tendsto (fun n => ranked hp (y n)) atTop (𝓝 (ranked hp x)) := by
  have hb : ∀ n r, 0 ≤ sorted (y n) r ∧ sorted (y n) r ≤ (ranked hp x) r :=
    fun n r => ⟨sorted_nonneg _ _, sorted_le hp hx (hy n) (hle n) r⟩
  refine dominated_limit hp (ranked hp x) (fun n => sorted (y n)) hb ?_
  intro r
  change Tendsto (fun n => sorted (y n) r) atTop (𝓝 (sorted x r))
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · by_cases hn : a < 0
    · exact Eventually.of_forall fun n => hn.trans_le (sorted_nonneg _ _)
    obtain ⟨v, hav, hv⟩ := exists_between ha
    have hvpos := lt_of_le_of_lt (not_lt.mp hn) hav
    have he : ∀ᶠ n in atTop, upper x v ⊆ upper (y n) v := by
      change ∀ᶠ n in atTop, ∀ j ∈ upper x v, v < y n j
      exact (finite_upper hp x hvpos).eventually_all.mpr fun j hj =>
        (hlim j).eventually_const_lt hj
    filter_upwards [he] with n hn'
    exact hav.trans ((lt_sorted_iff hp (y n) (hy n) hvpos r).mpr
      (((lt_sorted_iff hp x hx hvpos r).mp hv).trans_le
        (Set.ncard_le_ncard hn' (finite_upper hp (y n) hvpos))))
  · exact Eventually.of_forall fun n => lt_of_le_of_lt (hb n r).2 ha

theorem distinctRow_noTies (J : ℕ) (t : ℝ) (x : ℕ → ℝ) :
    noTies (distinctRow J t x) := by
  intro i hi j _ he
  have hi' : 0 < distinctRow J t x i := hi
  have hs := distinctRow_nonzero hi'.ne'
  have h := (distinctRow_exact (J := J) (t := t) (x := x) hi').mpr
    ⟨i, hs.1, hs.2.1.symm⟩
  exact h.unique rfl he.symm

/-- The finite distinct rounded rows, before ranking. -/
def coupledRows (hp : p ≠ ⊤) (x : Seq p) (hx : ∀ j, 0 ≤ x j)
    (J : ℕ) (t : ℝ) (ht : 0 < t) : Seq p :=
  dominated hp x (distinctRow J t x) (distinctRow_bounds ht hx J)

/-- Pathwise ranked convergence for every nonnegative tie-free ℓp sample. -/
theorem coupled_ranked_limit (hp : p ≠ ⊤) {J : ℕ → ℕ} {t : ℕ → ℝ}
    (hJ : Tendsto J atTop atTop) (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (x : Seq p) (hx : ∀ j, 0 ≤ x j) (hne : Function.Injective (x : ℕ → ℝ)) :
    Tendsto (fun n => ranked hp (coupledRows hp x hx (J n) (t n) (ht n)))
      atTop (𝓝 (ranked hp x)) :=
  ranked_limit hp x _ hne.injOn (fun n => distinctRow_noTies (J n) (t n) x)
    (fun n j => (distinctRow_bounds (ht n) hx (J n) j).2)
    (tendsto_distinctRow hJ ht ht0 hx hne)


private theorem positive_of_atom_ne_zero {v : ℝ} {s : Set Ray} (h : atom v s ≠ 0) :
    0 < v := by
  by_contra hv
  simp [atom, hv] at h

/-- Sorting a list without repeated positive values preserves the measure itself. -/
theorem points_ranked (hp : p ≠ ⊤) (x : Seq p) (ht : noTies x) :
    (points hp (ranked hp x)).val = (points hp x).val := by
  ext s _
  change Measure.sum (fun r => atom (sorted x r)) s = Measure.sum (fun j => atom (x j)) s
  rw [Measure.sum_apply_of_countable, Measure.sum_apply_of_countable]
  refine tsum_eq_tsum_of_ne_zero_bij (fun j => rank x j.val) ?_ ?_ ?_
  · intro i j heq
    exact Subtype.ext (rank_inj hp x ht
      (positive_of_atom_ne_zero i.property) (positive_of_atom_ne_zero j.property) heq)
  · intro r hr
    have h := selectedIndex_spec (positive_of_atom_ne_zero hr)
    have hj : atom (x (selectedIndex x r)) s ≠ 0 := by rw [h.2]; exact hr
    exact ⟨⟨selectedIndex x r, hj⟩, h.1⟩
  · intro j
    rw [sorted_at_rank hp x ht (positive_of_atom_ne_zero j.property)]

/-- Section 4: on every tie-free nonnegative sample in ℓp, the point measures of
    the distinct rounded rows converge vaguely to the sum of Dirac masses at the
    limiting coordinates. No rate assumption on the growing cutoff is needed. -/
theorem coupled_points_limit (hp : p ≠ ⊤) {J : ℕ → ℕ} {t : ℕ → ℝ}
    (hJ : Tendsto J atTop atTop) (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (x : Seq p) (hx : ∀ j, 0 ≤ x j) (hne : Function.Injective (x : ℕ → ℝ)) :
    Tendsto (fun n => points hp (coupledRows hp x hx (J n) (t n) (ht n)))
      atTop (𝓝 (points hp x)) :=
  ((continuous_points hp).tendsto x).comp (coupled_limit hp hJ ht ht0 x hx hne)

end Window.Vague
