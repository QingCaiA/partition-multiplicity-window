import Window.Targets
import Window.ExponentialMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Section 4, transfer from a coupling to the actual uniform laws on unordered
partitions. The assumptions about the coupling are stated explicitly below.
The proof uses the paper's t and J, and a shared sequence of exponential rows.
-/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BoundedContinuousFunction
namespace Window.RankTransfer

open Window.Vague
open scoped Classical
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The cutoff of §1. -/
def J (n : ℕ) : ℕ := ⌈Model.H n ^ 3 / Model.eps n⌉₊

theorem mesh_zero : Tendsto Model.t atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (6 : ℝ) * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hs : Tendsto Real.sqrt atTop atTop := by
    change Tendsto (fun x => Real.sqrt x) atTop atTop
    simp_rw [Real.sqrt_eq_rpow]
    exact tendsto_rpow_atTop (by norm_num)
  exact (hs.comp h).const_div_atTop Real.pi

theorem J_grows : Tendsto J atTop atTop := by
  have ht : Tendsto Model.t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨mesh_zero,
      (eventually_gt_atTop 0).mono fun _ hn => Model.t_pos hn⟩
  have hh : Tendsto Model.H atTop atTop := by
    unfold Model.H
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp ht.inv_tendsto_nhdsGT_zero
  have he : Tendsto Model.eps atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp mesh_zero
    · exact (eventually_gt_atTop 0).mono fun _ hn => Real.sqrt_pos.mpr (Model.t_pos hn)
  have h3 := (tendsto_pow_atTop (show 3 ≠ 0 by decide)).comp hh
  unfold J
  simp_rw [div_eq_mul_inv]
  exact tendsto_nat_ceil_atTop.comp (h3.atTop_mul_atTop₀ he.inv_tendsto_nhdsGT_zero)

private def Ordered (x : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i j, i < j → 0 < x j → x j < x i

private theorem order_unique {x y : ℕ → ℝ} (hx : Ordered x) (hy : Ordered y)
    (he : ∀ v : ℝ, 0 < v → ((∃ j, x j = v) ↔ ∃ j, y j = v)) : x = y := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_trichotomy (x k) (y k) with hk|hk|hk
    · have hk' := (hx.1 k).trans_lt hk
      obtain ⟨i, hi⟩ := (he _ hk').mpr ⟨k,rfl⟩
      rcases lt_trichotomy i k with h|rfl|h
      · exact ((hy.2 i k h hk').ne (hi.symm.trans (ih i h))).elim
      · exact (hk.ne hi).elim
      · exact (hk.asymm (hi ▸ hx.2 k i h (hi.symm ▸ hk'))).elim
    · exact hk
    · have hk' := (hy.1 k).trans_lt hk
      obtain ⟨i, hi⟩ := (he _ hk').mp ⟨k,rfl⟩
      rcases lt_trichotomy i k with h|rfl|h
      · exact ((hx.2 i k h hk').ne (hi.symm.trans (ih i h).symm)).elim
      · exact (hk.ne hi).elim
      · exact (hk.asymm (hi ▸ hy.2 k i h (hi.symm ▸ hk'))).elim

private theorem sorted_ordered (hp : p ≠ ⊤) (x : Vague.Seq p) (hx : noTies x) :
    Ordered (sorted x) := by
  refine ⟨sorted_nonneg _, fun i j hij hj => ?_⟩
  have hle := sorted_antitone hp x hx hij.le
  have hi := hj.trans_le hle
  have si := selectedIndex_spec hi
  have sj := selectedIndex_spec hj
  refine lt_of_le_of_ne hle fun heq => hij.ne ?_
  have hsame := hx (si.2.symm ▸ hi : 0 < x (selectedIndex x i))
    (sj.2.symm ▸ hj : 0 < x (selectedIndex x j)) (si.2.trans (heq.symm.trans sj.2.symm))
  exact si.1.symm.trans ((congrArg (rank x) hsame).trans sj.1)

private theorem model_ordered {n : ℕ} (hn : 0 < n) (q : Nat.Partition n) :
    Ordered (Model.ranked q) := by
  refine ⟨fun i => mul_nonneg (Model.t_pos hn).le (Nat.cast_nonneg _), ?_⟩
  intro i j hij hj
  have ht : j < (Model.occupied q).card :=
    lt_of_not_ge (fun h => hj.ne' (Model.ranked_zero h))
  let l := (Model.occupied q).sort (· ≥ ·)
  have hj' : j < l.length := by simpa [l] using ht
  have hi' := hij.trans hj'
  have hlt : l[j] < l[i] := (List.pairwise_iff_getElem.mp
    (Finset.sort_sorted_gt (Model.occupied q))) i j hi' hj' hij
  unfold Model.ranked
  rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hi']
  exact (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlt) (Model.t_pos hn))

/-- Positive multiplicities of the partition, exactly the occupied positive
    bins of the first J geometric rows. No ranking is assumed. -/
def Matching {n : ℕ} (q : Nat.Partition n) (x : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → (m ∈ Model.occupied q ↔
    ∃ j, j < J n ∧ ⌊x j / Model.t n⌋₊ = m)

private theorem model_values {n : ℕ} (q : Nat.Partition n) {v : ℝ} (hv : 0 < v) :
    (∃ j, Model.ranked q j = v) ↔ ∃ m ∈ Model.occupied q, (m : ℝ) * Model.t n = v := by
  let l := (Model.occupied q).sort (· ≥ ·)
  constructor
  · rintro ⟨j,hj⟩
    have hj' : j < (Model.occupied q).card :=
      lt_of_not_ge (fun h => hv.ne ((Model.ranked_zero h).symm.trans hj))
    have hlen : j < l.length := by simpa [l] using hj'
    refine ⟨l[j], (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlen), ?_⟩
    unfold Model.ranked at hj
    rw [List.getElem?_eq_getElem hlen] at hj
    rw [mul_comm]
    exact hj
  · rintro ⟨m,hm,hv'⟩
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hm)
    refine ⟨j, ?_⟩
    unfold Model.ranked
    rw [List.getElem?_eq_getElem hj, he, mul_comm]
    exact hv'

theorem partition_eq_rows (hp : p ≠ ⊤) {n : ℕ} (hn : 0 < n) (q : Nat.Partition n)
    (x : Vague.Seq p) (hx : ∀ j, 0 ≤ x j) (h : Matching q x) :
    Model.Y p q = ranked hp (coupledRows hp x hx (J n) (Model.t n) (Model.t_pos hn)) := by
  let y := coupledRows hp x hx (J n) (Model.t n) (Model.t_pos hn)
  have hy : noTies y := distinctRow_noTies (J n) (Model.t n) x
  apply Subtype.ext
  refine order_unique (model_ordered hn q) (sorted_ordered hp y hy) ?_
  intro v hv
  change (∃ j, Model.ranked q j = v) ↔ ∃ j, sorted y j = v
  rw [model_values q hv]
  constructor
  · rintro ⟨m, hm, he⟩
    obtain ⟨j,hj,hj'⟩ := (h m (Model.occupied_pos hm)).mp hm
    have hr : rounded (Model.t n) (x j) = v := by rw [rounded, hj', he]
    obtain ⟨i, hi, _⟩ := (distinctRow_exact (J := J n) (t := Model.t n)
      (x := x) hv).mpr ⟨j,hj,hr⟩
    have heq : y i = v := hi
    exact ⟨rank y i, (sorted_at_rank hp y hy (heq.symm ▸ hv)).trans heq⟩
  · rintro ⟨r,hr⟩
    have heq := (selectedIndex_spec (show 0 < sorted y r from hr.symm ▸ hv)).2.trans hr
    let i := selectedIndex y r
    have ht : distinctRow (J n) (Model.t n) x i = v := heq
    have hi := distinctRow_nonzero (ht.trans_ne hv.ne')
    have hf := hi.2.1.symm.trans ht
    let m := ⌊x i / Model.t n⌋₊
    have hp' : 0 < m := Nat.pos_of_ne_zero (fun h0 => by
      change (m : ℝ) * Model.t n = v at hf
      rw [h0, Nat.cast_zero, zero_mul] at hf
      exact hv.ne hf)
    exact ⟨m, (h m hp').mpr ⟨i, hi.1, rfl⟩, hf⟩

/-- The infinite decreasing list is a permutation and has no zero padding. -/
theorem sorted_perm (hp : p ≠ ⊤) (x : Vague.Seq p)
    (hx : ∀ j, 0 < x j) (hi : Function.Injective (x : ℕ → ℝ)) :
    StrictAnti (sorted x) ∧ ∃ σ : Equiv.Perm ℕ, ∀ j, sorted x j = x (σ j) := by
  have hpos : ∀ r, 0 < sorted x r := by
    intro r
    let s := Finset.range (r+1)
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image s (x : ℕ → ℝ)
      ⟨0,Finset.mem_range.mpr (Nat.succ_pos r)⟩
    have hv := half_pos (hx j)
    have hsub : (s : Set ℕ) ⊆ upper x (x j / 2) :=
      fun i hi' => (half_lt_self (hx j)).trans_le (hj i hi')
    have hcard := Set.ncard_le_ncard hsub (finite_upper hp x hv)
    rw [Set.ncard_coe_Finset, Finset.card_range] at hcard
    exact hv.trans ((lt_sorted_iff hp x hi.injOn hv r).mpr hcard)
  have hstrict : StrictAnti (sorted x) :=
    fun _ j hij => (sorted_ordered hp x hi.injOn).2 _ _ hij (hpos j)
  refine ⟨hstrict, ?_⟩
  have hbij : Function.Bijective (rank x) := by
    refine ⟨fun i j => rank_inj hp x hi.injOn (hx i) (hx j), fun r => ?_⟩
    exact ⟨_, (selectedIndex_spec (hpos r)).1⟩
  let σ := Equiv.ofBijective (rank x) hbij
  refine ⟨σ.symm, fun r => ?_⟩
  have he : rank x (σ.symm r) = r := σ.apply_symm_apply r
  exact (congrArg (sorted x) he.symm).trans (sorted_at_rank hp x hi.injOn (hx (σ.symm r)))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The unrounded limiting rows. -/
def row (E : ℕ → Ω → ℝ) (ω : Ω) (j : ℕ) := E j ω / ((j : ℝ) + 1)

/-- A coupling assumption at the level of bins, with no assumption about the
    convergence of ranks, test functions or point-measure laws. The uniform
    samples may be dependent across n. -/
structure Coupling (μ : Measure Ω) (E : ℕ → Ω → ℝ)
    (Q : (n : ℕ) → Ω → Nat.Partition n) : Prop where
  meas : ∀ j, Measurable (E j)
  indep : iIndepFun E μ
  tail : ∀ v : ℝ, 0 < v → ∀ j, μ.real {ω | v < E j ω} = Real.exp (-v)
  fibers : ∀ n q, MeasurableSet {ω | Q n ω = q}
  uniform : ∀ n q, μ.real {ω | Q n ω = q} = (Fintype.card (Nat.Partition n) : ℝ)⁻¹
  agreement : Tendsto (fun n => μ.real {ω | ¬ Matching (Q n ω) (row E ω)}) atTop (𝓝 0)

variable {E : ℕ → Ω → ℝ} {Q : (n : ℕ) → Ω → Nat.Partition n}

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
private theorem finite_test {n : ℕ} {A : Type*} [AddCommMonoid A]
    (q : Ω → Nat.Partition n) (f : Nat.Partition n → A) :
    (fun ω => f (q ω)) =
      fun ω => ∑ a : Nat.Partition n, {w | q w = a}.indicator (fun _ => f a) ω := by
  funext ω
  simp [Set.indicator_apply]

omit [IsProbabilityMeasure μ] in
theorem sampling_meas (h : Coupling μ E Q) (n : ℕ) :
    StronglyMeasurable (fun ω => Model.Y p (Q n ω)) := by
  rw [finite_test (Q n) (Model.Y p)]
  exact Finset.stronglyMeasurable_sum _ (fun q _ => stronglyMeasurable_const.indicator (h.fibers n q))

theorem sampling_integral (h : Coupling μ E Q) (n : ℕ) (f : Nat.Partition n → ℝ) :
    (∫ ω, f (Q n ω) ∂μ) = (∑ q, f q) / Fintype.card (Nat.Partition n) := by
  rw [finite_test (Q n) f]
  rw [integral_finset_sum _ (fun q _ => (integrable_const _).indicator (h.fibers n q))]
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_indicator_const (f q) (h.fibers n q), h.uniform, smul_eq_mul, mul_comm]

/-- Every subsequence admits a further selection along which the bin sets
    eventually agree almost surely. The selection need not be monotone. -/
theorem matching_selection (h : Coupling μ E Q) (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) :
    ∃ v : ℕ → ℕ, Tendsto v atTop atTop ∧
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Matching (Q (u (v n)) ω) (row E ω) := by
  let bad (k : ℕ) := {ω | ¬ Matching (Q k ω) (row E ω)}
  have hlim : Tendsto (fun i => μ.real (bad (u i))) atTop (𝓝 0) := h.agreement.comp hu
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

/-- Outside the null set where the sample fails to be in ℓp choose the zero
    sequence. Measurability of a version will follow from the a.s. subsequence. -/
def raw (hp : p ≠ ⊤) (E : ℕ → Ω → ℝ) (ω : Ω) : Vague.Seq p :=
  if h : Memℓp (row E ω) p then ranked hp (⟨row E ω, h⟩ : Vague.Seq p) else 0

omit [Fact (1 ≤ p)] in
theorem good_rows (hp : p ≠ ⊤) (hp' : 1 < p) (h : Coupling μ E Q) :
    ∀ᵐ ω ∂μ, Memℓp (row E ω) p ∧ (∀ j, 0 < row E ω j) ∧
      Function.Injective (row E ω) := by
  have he := Extremes.of_exponentials h.meas h.indep h.tail
  have hreal : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mpr hp'
  filter_upwards [Extremes.lp_ae he hreal, Extremes.positive_ae he,
    Extremes.no_ties he] with ω hm hpos hi
  exact ⟨memℓp_gen hm, hpos, hi⟩

omit [MeasurableSpace Ω] in
/-- On a sample with eventual agreement the sorted finite lists converge in
    norm. The shift drops n = 0, where the explicit mesh is not positive. -/
theorem sample_convergence (hp : p ≠ ⊤) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (ω : Ω) (hm : Memℓp (row E ω) p) (hpos : ∀ j, 0 < row E ω j)
    (hi : Function.Injective (row E ω))
    (ha : ∀ᶠ n in atTop, Matching (Q (u n) ω) (row E ω)) :
    Tendsto (fun n => Model.Y p (Q (u n) ω)) atTop (𝓝 (raw hp E ω)) := by
  let x : Vague.Seq p := ⟨row E ω, hm⟩
  have hx : ∀ j, 0 ≤ x j := fun j => (hpos j).le
  let F := fun n : ℕ =>
    ranked hp (coupledRows hp x hx (J (n+1)) (Model.t (n+1)) (Model.t_pos (Nat.succ_pos n)))
  have hf : Tendsto F atTop (𝓝 (ranked hp x)) :=
    coupled_ranked_limit hp (J_grows.comp (tendsto_add_atTop_nat 1))
      (fun n => Model.t_pos (Nat.succ_pos n))
      (mesh_zero.comp (tendsto_add_atTop_nat 1)) x hx hi
  let G := fun n : ℕ => F (n-1)
  have hg : Tendsto G atTop (𝓝 (ranked hp x)) := (tendsto_add_atTop_iff_nat 1).mp hf
  rw [raw, dif_pos hm]
  refine (hg.comp hu).congr' ?_
  filter_upwards [ha, hu.eventually (eventually_gt_atTop 0)] with n hn hn'
  change F (u n - 1) = _
  generalize hq : u n = k at *
  cases k with
  | zero => exact (lt_irrefl _ hn').elim
  | succ k =>
    exact (partition_eq_rows hp (Nat.succ_pos k) _ x hx hn).symm

theorem subsequence_ae (hp : p ≠ ⊤) (hp' : 1 < p) (h : Coupling μ E Q)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) :
    ∃ v : ℕ → ℕ, ∀ᵐ ω ∂μ, Tendsto (fun n => Model.Y p (Q (u (v n)) ω))
      atTop (𝓝 (raw hp E ω)) := by
  obtain ⟨v,hv,ha⟩ := matching_selection h u hu
  refine ⟨v, ?_⟩
  filter_upwards [ha, good_rows hp hp' h] with ω hω hg
  exact sample_convergence hp (hu.comp hv) ω hg.1 hg.2.1 hg.2.2 hω

/-- Conditional result for all bounded continuous tests on the normed space.
    A single asymptotic bin coupling suffices. -/
theorem weak_raw (hp : p ≠ ⊤) (hp' : 1 < p) (h : Coupling μ E Q) :
    Targets.Weak (fun _ q => Model.Y p q) μ (raw hp E) := by
  intro φ
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨v,hv⟩ := subsequence_ae hp hp' h u hu
  refine ⟨v, ?_⟩
  let F := fun n ω => φ (Model.Y p (Q (u (v n)) ω))
  have hlim : Tendsto (fun n => ∫ ω, F n ω ∂μ) atTop (𝓝 (∫ ω, φ (raw hp E ω) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
    · exact fun n => (φ.continuous.comp_stronglyMeasurable
        (sampling_meas h (u (v n)))).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => Eventually.of_forall fun _ => φ.norm_coe_le_norm _
    · filter_upwards [hv] with ω hω
      exact (φ.continuous.tendsto _).comp hω
  exact hlim.congr' (Eventually.of_forall fun n =>
    sampling_integral h (u (v n)) (fun q => φ (Model.Y p q)))

local instance (p : ℝ≥0∞) [Fact (1 ≤ p)] : MeasurableSpace (Vague.Seq p) :=
  borel (Vague.Seq p)
local instance (p : ℝ≥0∞) [Fact (1 ≤ p)] : BorelSpace (Vague.Seq p) := ⟨rfl⟩

/-- From first-row coupling to the exact statement of the uniform ranked limit.
    A measurable limiting version is obtained from an a.s. convergent subsequence. -/
theorem ranked_of_coupling (hp : p ≠ ⊤) (hp' : 1 < p) (h : Coupling μ E Q) :
    Targets.RankedLimit p := by
  obtain ⟨v,hv⟩ := subsequence_ae hp hp' h id tendsto_id
  have hm : AEStronglyMeasurable (raw hp E) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n ω => Model.Y p (Q (v n) ω))
      (fun n => (sampling_meas h (v n)).aestronglyMeasurable) hv
  refine ⟨Ω, inferInstance, μ, inferInstance, hm.mk _, ?_, ?_⟩
  · refine ⟨hm.stronglyMeasurable_mk.measurable, E, h.meas, h.indep, h.tail, ?_⟩
    filter_upwards [hm.ae_eq_mk, good_rows hp hp' h] with ω he hg
    rw [← he, raw, dif_pos hg.1]
    exact sorted_perm hp (⟨row E ω, hg.1⟩ : Vague.Seq p) hg.2.1 hg.2.2
  · intro φ
    have heq : (∫ ω, φ (hm.mk _ ω) ∂μ) = ∫ ω, φ (raw hp E ω) ∂μ :=
      integral_congr_ae (hm.ae_eq_mk.mono fun _ he => congrArg φ he.symm)
    rw [heq]
    exact weak_raw hp hp' h φ

theorem points_of_coupling (hp : p ≠ ⊤) (hp' : 1 < p) (h : Coupling μ E Q) :
    Targets.PointLimit p hp :=
  Targets.points_of_ranked hp (ranked_of_coupling hp hp' h)

end Window.RankTransfer
