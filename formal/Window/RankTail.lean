import Window.Vague
import Window.ExponentialMoments
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Ranked tail costs in Section 4

For a larger list of nonnegative values each order statistic increases.
The convex power inequality (a-b)^p ≤ a^p - b^p and preservation of
p-sums under sorting give an explicit comparison with the discarded rows.
-/

open Filter Set MeasureTheory Window.Vague Window.Extremes
open scoped ENNReal Topology
noncomputable section
namespace Window.RankTail
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ} {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]

theorem pow_gap {a b r : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (hr : 1 ≤ r) :
    ‖a - b‖ ^ r ≤ ‖a‖ ^ r - ‖b‖ ^ r := by
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hab), Real.norm_of_nonneg (hb.trans hab),
    Real.norm_of_nonneg hb, le_sub_iff_add_le]
  simpa only [sub_add_cancel] using
    Real.add_rpow_le_rpow_add (sub_nonneg.mpr hab) hb hr

private theorem rank_power (hp : p ≠ ⊤) : 1 ≤ p.toReal := by
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp hp1.out

/-- Positive coordinates are in bijection with the positive entries of the
ranked list. In particular the infinite p-sums are identical. -/
theorem sorted_sum (hp : p ≠ ⊤) (x : Seq p) (hx : ∀ j, 0 ≤ x j) (hu : noTies x) :
    (∑' j, ‖sorted x j‖ ^ p.toReal) = ∑' j, ‖x j‖ ^ p.toReal := by
  have hpos : 0 < p.toReal := zero_lt_one.trans_le (rank_power hp)
  have hne : ∀ j, ‖x j‖ ^ p.toReal ≠ 0 → 0 < x j := by
    intro j hj
    refine lt_of_le_of_ne (hx j) fun he => ?_
    exact hj (by rw [← he, norm_zero, Real.zero_rpow hpos.ne'])
  refine tsum_eq_tsum_of_ne_zero_bij (fun j => rank x j.val) ?_ ?_ ?_
  · intro i j he
    exact Subtype.ext (rank_inj hp x hu (hne _ i.property) (hne _ j.property) he)
  · intro r hr
    have hpr : 0 < sorted x r := by
      refine lt_of_le_of_ne (sorted_nonneg _ _) fun he => ?_
      exact hr (by dsimp only; rw [← he, norm_zero, Real.zero_rpow hpos.ne'])
    have hs := selectedIndex_spec hpr
    have hne' : ‖x (selectedIndex x r)‖ ^ p.toReal ≠ 0 := by rw [hs.2]; exact hr
    exact ⟨⟨selectedIndex x r, hne'⟩, hs.1⟩
  · intro j
    rw [sorted_at_rank hp x hu (hne _ j.property)]

/-- Coordinate form of the p-th power of the ranked distance. -/
def cost (r : ℝ) (a b : ℕ → ℝ) :=
  ∑' j, ‖sorted a j - sorted b j‖ ^ r

theorem cost_eq_norm (hp : p ≠ ⊤) (a b : Seq p) :
    cost p.toReal a b = ‖ranked hp a - ranked hp b‖ ^ p.toReal := by
  rw [lp.norm_rpow_eq_tsum (zero_lt_one.trans_le (rank_power hp))]
  rfl

/-- General deletion lemma. Only domination and equality on the retained prefix
are needed. The larger and smaller lists may be finite or countable. -/
theorem rank_gap (hp : p ≠ ⊤) (a b : Seq p) (ha : noTies a) (hb : noTies b)
    (hb0 : ∀ j, 0 ≤ b j) (hle : ∀ j, b j ≤ a j) :
    cost p.toReal a b ≤
      (∑' j, ‖a j‖ ^ p.toReal) - (∑' j, ‖b j‖ ^ p.toReal) := by
  have hpos := zero_lt_one.trans_le (rank_power hp)
  have has : Summable (fun i => ‖sorted a i‖ ^ p.toReal) :=
    (lp.memℓp (ranked hp a)).summable hpos
  have hbs : Summable (fun i => ‖sorted b i‖ ^ p.toReal) :=
    (lp.memℓp (ranked hp b)).summable hpos
  have hds : Summable (fun i => ‖sorted a i - sorted b i‖ ^ p.toReal) :=
    (lp.memℓp (ranked hp a - ranked hp b)).summable hpos
  rw [← sorted_sum hp a (fun j => (hb0 j).trans (hle j)) ha,
    ← sorted_sum hp b hb0 hb, ← has.tsum_sub hbs]
  exact hds.tsum_le_tsum (fun i => pow_gap (sorted_nonneg b i)
    (sorted_le hp ha hb hle i) (rank_power hp)) (has.sub hbs)

theorem rank_tail (hp : p ≠ ⊤) (a b x : Seq p) (d : ℕ)
    (ha : noTies a) (hb : noTies b) (hb0 : ∀ j, 0 ≤ b j)
    (hle : ∀ j, b j ≤ a j) (hax : ∀ j, a j ≤ x j) (he : ∀ j < d, b j = a j) :
    cost p.toReal a b ≤ ∑' j : ℕ, ‖x (j+d)‖ ^ p.toReal := by
  have hpos := zero_lt_one.trans_le (rank_power hp)
  have has := (lp.memℓp a).summable hpos
  have hbs := (lp.memℓp b).summable hpos
  have hxs := (lp.memℓp x).summable hpos
  have hsum : (∑ j ∈ Finset.range d, ‖b j‖ ^ p.toReal) =
      ∑ j ∈ Finset.range d, ‖a j‖ ^ p.toReal :=
    Finset.sum_congr rfl fun j hj => by rw [he j (Finset.mem_range.mp hj)]
  refine (rank_gap hp a b ha hb hb0 hle).trans ?_
  rw [← has.sum_add_tsum_nat_add d, ← hbs.sum_add_tsum_nat_add d, hsum,
    add_sub_add_left_eq_sub]
  refine (sub_le_self _ (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
  apply (summable_nat_add_iff d |>.mpr has).tsum_le_tsum _
    ((summable_nat_add_iff d).mpr hxs)
  intro j
  apply Real.rpow_le_rpow (norm_nonneg _) _ hpos.le
  rw [Real.norm_of_nonneg ((hb0 (j+d)).trans (hle _))]
  exact (hax _).trans (le_abs_self _)

/-- The rounded and deduplicated rows appearing on the left side of (6). -/
theorem rounded_tail (hp : p ≠ ⊤) (x : Seq p) (hx : ∀ j, 0 ≤ x j)
    {J d : ℕ} (hd : d ≤ J) {t : ℝ} (ht : 0 < t) :
    cost p.toReal (distinctRow J t x) (distinctRow d t x) ≤
      ∑' j : ℕ, ‖x (j+d)‖ ^ p.toReal := by
  have he : ∀ j < d, distinctRow d t x j = distinctRow J t x j := by
    intro j hj
    simp only [distinctRow, hj, hj.trans_le hd, true_and]
  have hle : ∀ j, distinctRow d t x j ≤ distinctRow J t x j := by
    intro j
    by_cases hj : j < d
    · exact (he j hj).le
    · simpa only [distinctRow, hj, false_and, if_false] using
        (distinctRow_bounds ht hx J j).1
  exact rank_tail hp (coupledRows hp x hx J t ht) (coupledRows hp x hx d t ht) x d
    (distinctRow_noTies _ _ _) (distinctRow_noTies _ _ _)
    (fun j => (distinctRow_bounds ht hx d j).1) hle
    (fun j => (distinctRow_bounds ht hx J j).2) he

/-- The limiting sequence truncated after d rows. -/
def takeRows (d : ℕ) (x : ℕ → ℝ) (j : ℕ) := if j < d then x j else 0

theorem takeRows_noTies {x : ℕ → ℝ} (hx : noTies x) (d : ℕ) : noTies (takeRows d x) := by
  intro i hi j hj he
  change 0 < takeRows d x i at hi
  change 0 < takeRows d x j at hj
  by_cases hi' : i < d <;> by_cases hj' : j < d <;>
    simp [takeRows, hi', hj'] at hi hj he
  exact hx hi hj he

theorem limit_tail (hp : p ≠ ⊤) (x : Seq p) (hx : ∀ j, 0 ≤ x j)
    (hu : noTies x) (d : ℕ) :
    cost p.toReal x (takeRows d x) ≤ ∑' j : ℕ, ‖x (j+d)‖ ^ p.toReal := by
  have hb : ∀ j, 0 ≤ takeRows d x j ∧ takeRows d x j ≤ x j := by
    intro j
    unfold takeRows
    split <;> simp [hx]
  exact rank_tail hp x (dominated hp x _ hb) x d hu (takeRows_noTies hu d)
    (fun j => (hb j).1) (fun j => (hb j).2) (fun _ => le_rfl)
    (fun j hj => if_pos hj)

/-! Measurability is established before using the comparison of expectations. -/

/-- Select a row by the finite set of rows above it. -/
private def position (Y : Ω → ℕ → ℝ) (r j : ℕ) : Set Ω :=
  {ω | 0 < Y ω j ∧ (upper (Y ω) (Y ω j)).Finite ∧ rank (Y ω) j = r}

private theorem measurable_position {Y : Ω → ℕ → ℝ}
    (hm : ∀ i, Measurable (fun ω => Y ω i)) (r j : ℕ) :
    MeasurableSet (position Y r j) := by
  have heq : position Y r j =
      {ω | 0 < Y ω j} ∩ ⋃ s : Finset ℕ, ⋃ (_ : s.card = r),
        {ω | upper (Y ω) (Y ω j) = (s : Set ℕ)} := by
    ext ω
    simp only [position, rank, mem_setOf_eq, mem_inter_iff, mem_iUnion]
    apply and_congr_right
    intro _
    constructor
    · intro hw
      exact ⟨hw.1.toFinset, by simpa [← Set.ncard_coe_Finset] using hw.2,
        hw.1.coe_toFinset.symm⟩
    · rintro ⟨s, hs, hω⟩
      rw [hω, Set.ncard_coe_Finset]
      exact ⟨s.finite_toSet, hs⟩
  rw [heq]
  refine (measurableSet_lt measurable_const (hm j)).inter
    (MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => ?_)
  have hset : {ω | upper (Y ω) (Y ω j) = (s : Set ℕ)} =
      ⋂ i, (if i ∈ s then {ω | Y ω j < Y ω i} else {ω | Y ω j < Y ω i}ᶜ) := by
    ext ω
    rw [mem_setOf_eq, Set.ext_iff, Set.mem_iInter]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ s <;> simp [hi, upper]
  rw [hset]
  refine MeasurableSet.iInter fun i => ?_
  split
  · exact measurableSet_lt (hm j) (hm i)
  · exact (measurableSet_lt (hm j) (hm i)).compl

omit [IsProbabilityMeasure μ] in
theorem aemeasurable_sorted (hp : p ≠ ⊤) {Y : Ω → ℕ → ℝ}
    (hm : ∀ i, Measurable (fun ω => Y ω i))
    (hy : ∀ᵐ ω ∂μ, Memℓp (Y ω) p ∧ noTies (Y ω)) (r : ℕ) :
    AEMeasurable (fun ω => sorted (Y ω) r) μ := by
  let F := fun j => (position Y r j).indicator (fun ω => ENNReal.ofReal (Y ω j))
  have hf : ∀ j, Measurable (F j) := fun j =>
    (hm j).ennreal_ofReal.indicator (measurable_position hm r j)
  refine (Measurable.ennreal_tsum hf).ennreal_toReal.aemeasurable.congr ?_
  filter_upwards [hy] with ω hω
  let y : Seq p := ⟨Y ω, hω.1⟩
  have hpos : ∀ i, ω ∈ position Y r i ↔ 0 < Y ω i ∧ rank (Y ω) i = r := by
    intro i
    exact ⟨fun hi => ⟨hi.1, hi.2.2⟩, fun hi => ⟨hi.1, finite_upper hp y hi.1, hi.2⟩⟩
  change (∑' j, F j ω).toReal = sorted (Y ω) r
  by_cases he : ∃ i, ω ∈ position Y r i
  · obtain ⟨i, hi⟩ := he
    have hi' := (hpos i).mp hi
    rw [tsum_eq_single i]
    · rw [show F i ω = ENNReal.ofReal (Y ω i) from Set.indicator_of_mem hi _,
        ENNReal.toReal_ofReal hi'.1.le, ← hi'.2]
      exact (sorted_at_rank hp y hω.2 hi'.1).symm
    · intro j hji
      apply Set.indicator_of_not_mem
      intro hj
      have hj' := (hpos j).mp hj
      exact hji (rank_inj hp y hω.2 hj'.1 hi'.1 (hj'.2.trans hi'.2.symm))
  · have hz : ∀ j, F j ω = 0 := fun j =>
      Set.indicator_of_not_mem (fun hj => he ⟨j, hj⟩) _
    have hs : ¬ ∃ i, 0 < Y ω i ∧ rank (Y ω) i = r := by
      rintro ⟨i, hi⟩
      exact he ⟨i, (hpos i).mpr hi⟩
    simp only [hz, tsum_zero, ENNReal.toReal_zero, sorted, dif_neg hs]

omit [IsProbabilityMeasure μ] in
private theorem cost_measurable {A B : Ω → ℕ → ℝ} (r : ℝ)
    (ha : ∀ i, AEMeasurable (fun ω => sorted (A ω) i) μ)
    (hb : ∀ i, AEMeasurable (fun ω => sorted (B ω) i) μ) :
    AEStronglyMeasurable (fun ω => cost r (A ω) (B ω)) μ := by
  let F := fun j ω => ENNReal.ofReal (‖sorted (A ω) j - sorted (B ω) j‖ ^ r)
  have hm : ∀ j, AEMeasurable (F j) μ :=
    fun j => (((ha j).sub (hb j)).norm.pow_const r).ennreal_ofReal
  apply AEMeasurable.aestronglyMeasurable
  refine (AEMeasurable.ennreal_tsum hm).ennreal_toReal.congr (Eventually.of_forall fun ω => ?_)
  change (∑' j, F j ω).toReal = _
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun _ => ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)

private theorem measurable_rows (X : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (X j))
    (J : ℕ) (t : ℝ) (j : ℕ) :
    Measurable (fun ω => distinctRow J t (fun i => X i ω) j) := by
  have hr : ∀ i, Measurable (fun ω => rounded t (X i ω)) := by
    intro i
    exact ((Measurable.of_discrete (f := fun m : ℕ => (m : ℝ))).comp
      ((Nat.floor_mono (R := ℝ)).measurable.comp ((hm i).div_const t))).mul_const _
  apply Measurable.ite _ (hr j) measurable_const
  change MeasurableSet ({_ω : Ω | j < J} ∩
    {ω | ∀ i ∈ Finset.range j, rounded t (X i ω) ≠ rounded t (X j ω)})
  have hJ : MeasurableSet {_ω : Ω | j < J} := by
    by_cases hj : j < J <;> simp [hj]
  refine hJ.inter ?_
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (measurableSet_eq_fun (hr i) (hr j)).compl

omit [Fact (1 ≤ p)] in
private theorem positive_power (hp : p ≠ ⊤) (hp' : 1 < p) : 1 < p.toReal := by
  simpa only [ENNReal.toReal_one] using
    (ENNReal.toReal_lt_toReal ENNReal.one_lt_top.ne hp).mpr hp'

def sample (X : ℕ → Ω → ℝ) (ω : Ω) := fun i => X i ω

private def Good (p : ℝ≥0∞) (x : ℕ → ℝ) :=
  Memℓp x p ∧ (∀ i, 0 ≤ x i) ∧ noTies x

def roundedCost (r : ℝ) (J d : ℕ) (t : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :=
  cost r (distinctRow J t (sample X ω)) (distinctRow d t (sample X ω))

def limitCost (r : ℝ) (d : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :=
  cost r (sample X ω) (takeRows d (sample X ω))

variable (h : ScaledExponentials μ X)
include h

omit hp1 in
private theorem good_ae (hp : p ≠ ⊤) (hp' : 1 < p) :
    ∀ᵐ ω ∂μ, Good p (sample X ω) := by
  filter_upwards [lp_ae h (positive_power hp hp'), positive_ae h, no_ties h] with ω hℓ hx hi
  exact ⟨memℓp_gen hℓ, fun i => (hx i).le, hi.injOn⟩

omit hp1 in
private theorem expected_bound (hp : p ≠ ⊤) (hp' : 1 < p) (d : ℕ) {F : Ω → ℝ}
    (hm : AEStronglyMeasurable F μ)
    (hb : ∀ᵐ ω ∂μ, 0 ≤ F ω ∧ F ω ≤ ∑' j : ℕ, ‖X (j+d) ω‖ ^ p.toReal) :
    Integrable F μ ∧
    (∫ ω, F ω ∂μ) ≤ Real.Gamma (p.toReal + 1) *
        ∑' j : ℕ, 1 / (((j+d : ℕ) : ℝ) + 1) ^ p.toReal := by
  have hgt := positive_power hp hp'
  have hg : Integrable (fun ω => ∑' j : ℕ, ‖X (j+d) ω‖ ^ p.toReal) μ := by
    apply Integrable.of_integral_ne_zero
    rw [expected_p_tail h hgt d]
    exact (mul_pos (Real.Gamma_pos_of_pos (by linarith))
      ((summable_tail hgt d).tsum_pos (fun _ => by positivity) 0 (by positivity))).ne'
  have hf := hg.mono' hm (hb.mono fun _ hw => (Real.norm_of_nonneg hw.1).trans_le hw.2)
  exact ⟨hf, (integral_mono_ae hf hg (hb.mono fun _ hw => hw.2)).trans_eq
    (expected_p_tail h hgt d)⟩

/-- Equation (6) at every positive mesh, with the full Gamma-factor bound.
Integrability of the left-hand side is part of the conclusion. -/
theorem expected_rounded_tail (hp : p ≠ ⊤) (hp' : 1 < p)
    {J d : ℕ} (hd : d ≤ J) {t : ℝ} (ht : 0 < t) :
    Integrable (roundedCost p.toReal J d t X) μ ∧
    (∫ ω, roundedCost p.toReal J d t X ω ∂μ) ≤
      Real.Gamma (p.toReal + 1) * ∑' j : ℕ, 1 / (((j+d : ℕ) : ℝ) + 1) ^ p.toReal := by
  let Y := fun k ω => distinctRow k t (sample X ω)
  have hm : ∀ k i, AEMeasurable (fun ω => sorted (Y k ω) i) μ := by
    intro k
    apply aemeasurable_sorted hp (measurable_rows X h.meas k t)
    filter_upwards [good_ae h hp hp'] with ω hw
    let x : Seq p := ⟨sample X ω, hw.1⟩
    exact ⟨lp.memℓp (coupledRows hp x hw.2.1 k t ht), distinctRow_noTies k t _⟩
  refine expected_bound h hp hp' d (cost_measurable p.toReal (hm J) (hm d)) ?_
  filter_upwards [good_ae h hp hp'] with ω hw
  let x : Seq p := ⟨sample X ω, hw.1⟩
  exact ⟨tsum_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _),
    rounded_tail hp x hw.2.1 hd ht⟩

/-- The same estimate between the full ordered point sequence and the order
statistics of its first d unsorted rows, before any rounding. -/
theorem expected_limit_tail (hp : p ≠ ⊤) (hp' : 1 < p) (d : ℕ) :
    Integrable (limitCost p.toReal d X) μ ∧
    (∫ ω, limitCost p.toReal d X ω ∂μ) ≤
      Real.Gamma (p.toReal + 1) * ∑' j : ℕ, 1 / (((j+d : ℕ) : ℝ) + 1) ^ p.toReal := by
  let Y := fun ω => takeRows d (sample X ω)
  have hm : ∀ i, Measurable (fun ω => Y ω i) := by
    intro i
    by_cases hi : i < d
    · simpa only [Y, takeRows, hi, if_true, sample] using h.meas i
    · simp only [Y, takeRows, hi, if_false]
      exact measurable_const
  have hx : ∀ i, AEMeasurable (fun ω => sorted (sample X ω) i) μ := by
    refine aemeasurable_sorted hp (Y := sample X) h.meas ?_
    exact (good_ae h hp hp').mono fun _ hw => ⟨hw.1, hw.2.2⟩
  have hy : ∀ i, AEMeasurable (fun ω => sorted (Y ω) i) μ := by
    apply aemeasurable_sorted hp hm
    filter_upwards [good_ae h hp hp'] with ω hw
    let x : Seq p := ⟨sample X ω, hw.1⟩
    have hb : ∀ i, 0 ≤ Y ω i ∧ Y ω i ≤ x i := by
      intro i
      change 0 ≤ takeRows d (sample X ω) i ∧ takeRows d (sample X ω) i ≤ sample X ω i
      unfold takeRows
      split <;> simp [hw.2.1]
    exact ⟨lp.memℓp (dominated hp x _ hb), takeRows_noTies hw.2.2 d⟩
  refine expected_bound h hp hp' d (cost_measurable p.toReal hx hy) ?_
  filter_upwards [good_ae h hp hp'] with ω hw
  let x : Seq p := ⟨sample X ω, hw.1⟩
  exact ⟨tsum_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _),
    limit_tail hp x hw.2.1 hw.2.2 d⟩


/-- Uniformity in the mesh and in the larger cutoff, stated for arbitrary
sequences of these parameters. -/
theorem expected_rounded_tail_vanishes (hp : p ≠ ⊤) (hp' : 1 < p)
    {J : ℕ → ℕ} {t : ℕ → ℝ} (hJ : ∀ d, d ≤ J d) (ht : ∀ d, 0 < t d) :
    Tendsto (fun d => ∫ ω, roundedCost p.toReal (J d) d (t d) X ω ∂μ)
      atTop (𝓝 0) := by
  have hgt := positive_power hp hp'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (expected_p_tail_vanishes h hgt)
  · exact fun _ => integral_nonneg fun _ =>
      tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  · intro d
    dsimp only
    rw [expected_p_tail h hgt d]
    exact (expected_rounded_tail h hp hp' (hJ d) (ht d)).2

theorem expected_limit_tail_vanishes (hp : p ≠ ⊤) (hp' : 1 < p) :
    Tendsto (fun d => ∫ ω, limitCost p.toReal d X ω ∂μ) atTop (𝓝 0) := by
  have hgt := positive_power hp hp'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (expected_p_tail_vanishes h hgt)
  · exact fun _ => integral_nonneg fun _ =>
      tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  · intro d
    dsimp only
    rw [expected_p_tail h hgt d]
    exact (expected_limit_tail h hp hp' d).2

end Window.RankTail
