import Mathlib.Probability.Integration
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exceedances of independent exponential points

Row `j : ℕ` has paper index `j+1`. Its point is the scaled variable
`X j = E (j+1) / (j+1)`. The hypotheses used here are independence,
measurability and the one-dimensional survival functions. We derive
almost-sure finiteness, equation (7), and the first two rank CDFs.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators ENNReal
noncomputable section
namespace Window.Extremes
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ} {x : ℝ}

/-- The survival function of row j, with indices starting at zero. -/
def q (x : ℝ) (j : ℕ) : ℝ := Real.exp (-((j : ℝ) + 1) * x)

theorem q_pos (x : ℝ) (j : ℕ) : 0 < q x j := Real.exp_pos _

theorem q_le (hx : 0 < x) (j : ℕ) : q x j ≤ Real.exp (-x) := by
  apply Real.exp_le_exp.mpr
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem q_lt_one (hx : 0 < x) (j : ℕ) : q x j < 1 :=
  (q_le hx j).trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))

theorem summable_q (hx : 0 < x) : Summable (q x) := by
  have h : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h' := (summable_geometric_of_lt_one (Real.exp_pos (-x)).le h).mul_right
    (Real.exp (-x))
  refine h'.congr fun j => ?_
  change Real.exp (-x) ^ j * Real.exp (-x) = q x j
  rw [← Real.exp_nat_mul, ← Real.exp_add, q]
  congr 1
  ring

theorem summable_odds (hx : 0 < x) :
    Summable (fun j => q x j / (1 - q x j)) := by
  have h : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  apply Summable.of_nonneg_of_le _ _ ((summable_q hx).mul_right ((1 - Real.exp (-x))⁻¹))
  · exact fun i => div_nonneg (q_pos x i).le (sub_nonneg.mpr (q_lt_one hx i).le)
  · intro i
    change q x i / (1 - q x i) ≤ q x i * (1 - Real.exp (-x))⁻¹
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (q_pos x i).le (sub_pos.mpr h)
      (sub_le_sub_left (q_le hx i) 1)

theorem multipliable_pgf (hx : 0 < x) (s : ℝ) :
    Multipliable (fun j => 1 + (s - 1) * q x j) :=
  Real.multipliable_one_add_of_summable ((summable_q hx).mul_left (s - 1))

/-- The random set of indices of points strictly above x. -/
def above (X : ℕ → Ω → ℝ) (x : ℝ) (ω : Ω) : Set ℕ := {j | x < X j ω}

/-- We assume the usual marginal exponential tails only on the positive half-line. -/
structure ScaledExponentials (μ : Measure Ω) (X : ℕ → Ω → ℝ) : Prop where
  meas : ∀ j, Measurable (X j)
  indep : iIndepFun X μ
  tail : ∀ (x : ℝ), 0 < x → ∀ j, μ.real {ω | x < X j ω} = q x j


/- Scale independent unit exponential variables to the points used in Section 4. -/
omit [IsProbabilityMeasure μ] in
theorem of_exponentials {E : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (E j)) (hind : iIndepFun E μ)
    (hsurv : ∀ y : ℝ, 0 < y → ∀ j, μ.real {ω | y < E j ω} = Real.exp (-y)) :
    ScaledExponentials μ (fun j ω => E j ω / ((j : ℝ) + 1)) := by
  refine ⟨fun j => (hmeas j).div_const _, ?_, ?_⟩
  · exact hind.comp (fun j (y : ℝ) => y / ((j : ℝ) + 1))
      (fun j => measurable_id.div_const _)
  · intro x hx j
    have hj : 0 < (j : ℝ) + 1 := by positivity
    have hset : {ω | x < E j ω / ((j : ℝ) + 1)} =
        {ω | x * ((j : ℝ) + 1) < E j ω} := by
      ext ω
      exact lt_div_iff₀ hj
    rw [hset, hsurv _ (mul_pos hx hj), q]
    congr 1
    ring

variable (h : ScaledExponentials μ X)
include h

theorem finite_above (hx : 0 < x) : ∀ᵐ ω ∂μ, (above X x ω).Finite := by
  apply ae_finite_setOf_mem (s := fun j => {ω | x < X j ω})
  have heq : (fun j => μ {ω | x < X j ω}) = fun j => ENNReal.ofReal (q x j) := by
    funext j
    rw [← h.tail x hx j, ofReal_measureReal]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun j => (q_pos x j).le) (summable_q hx)]
  exact ENNReal.ofReal_ne_top

private def factor (x s y : ℝ) := if x < y then s else (1 : ℝ)

omit h in
private theorem factor_meas (x s : ℝ) : Measurable (factor x s) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

private theorem factor_integral (hx : 0 < x) (s : ℝ) (j : ℕ) :
    (∫ ω, factor x s (X j ω) ∂μ) = 1 + (s - 1) * q x j := by
  have hm : MeasurableSet {ω | x < X j ω} := measurableSet_lt measurable_const (h.meas j)
  have ht : (fun ω => factor x s (X j ω)) =
      fun ω => 1 + ({ω | x < X j ω} : Set Ω).indicator (fun _ => s - 1) ω := by
    funext ω
    by_cases hω : x < X j ω <;> simp [factor, hω]
  rw [ht, integral_add (integrable_const 1) ((integrable_const (s - 1)).indicator hm),
    integral_const, integral_indicator_const _ hm, h.tail x hx, measureReal_univ_eq_one,
    smul_eq_mul, smul_eq_mul]
  ring

omit [IsProbabilityMeasure μ] in
private theorem factors_meas (x s : ℝ) (n : ℕ) :
    Measurable (fun ω => ∏ j ∈ Finset.range n, factor x s (X j ω)) :=
  Finset.measurable_prod _ fun j _ => (factor_meas x s).comp (h.meas j)

private theorem finite_pgf (hx : 0 < x) (s : ℝ) (n : ℕ) :
    (∫ ω, ∏ j ∈ Finset.range n, factor x s (X j ω) ∂μ) =
      ∏ j ∈ Finset.range n, (1 + (s - 1) * q x j) := by
  let f (j : ℕ) := factor x s ∘ X j
  have hfi : iIndepFun f μ := h.indep.comp (fun _ => factor x s) (fun _ => factor_meas x s)
  have hfm : ∀ j, Measurable (f j) := fun j => (factor_meas x s).comp (h.meas j)
  induction n with
  | zero => simp
  | succ n ih =>
    have hprod : Measurable (∏ j ∈ Finset.range n, f j) := by
      convert factors_meas h x s n using 1
      ext ω
      rw [Finset.prod_apply]
      rfl
    have hind := (hfi.indepFun_prod_range_succ hfm n).integral_mul'
      hprod.aestronglyMeasurable (hfm n).aestronglyMeasurable
    simp only [Finset.prod_apply, f, Function.comp_apply] at hind
    simp only [Finset.prod_range_succ]
    rw [hind]
    have hfun : (∏ j ∈ Finset.range n, factor x s ∘ X j) =
        fun ω => ∏ j ∈ Finset.range n, factor x s (X j ω) := by
      ext ω
      rw [Finset.prod_apply]
      rfl
    rw [hfun, ih]
    exact congrArg (fun a => (∏ j ∈ Finset.range n, (1 + (s - 1) * q x j)) * a)
      (factor_integral h hx s n)

omit h [MeasurableSpace Ω] in
private theorem factor_prod (X : ℕ → Ω → ℝ) (x s : ℝ) (ω : Ω) (n : ℕ) :
    (∏ j ∈ Finset.range n, factor x s (X j ω)) =
      s ^ ((Finset.range n).filter (fun j => x < X j ω)).card := by
  unfold factor
  rw [← Finset.prod_filter, Finset.prod_const]

/-- Equation (7), including the probability of no exceedance at s = 0. -/
theorem pgf (hx : 0 < x) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, s ^ (above X x ω).ncard ∂μ) = ∏' j, (1 + (s - 1) * q x j) := by
  have hp := (multipliable_pgf hx s).hasProd.tendsto_prod_nat
  simp_rw [← finite_pgf h hx] at hp
  refine tendsto_nhds_unique ?_ hp
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (factors_meas h x s n).aestronglyMeasurable) (integrable_const _)
  · intro n
    filter_upwards with ω
    rw [factor_prod, Real.norm_of_nonneg (pow_nonneg hs.1 _)]
    exact pow_le_one₀ hs.1 hs.2
  · filter_upwards [finite_above h hx] with ω hω
    obtain ⟨b, hb⟩ := hω.bddAbove
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (b + 1)] with n hn
    have heq : above X x ω =
        ↑((Finset.range n).filter (fun j => x < X j ω)) := by
      ext j
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hj => ⟨lt_of_le_of_lt (hb hj) hn, hj⟩, fun hj => hj.2⟩
    rw [factor_prod, heq, Set.ncard_coe_Finset]

/-- The maximum is at most x exactly when every single point is at most x. -/
theorem maximum_cdf (hx : 0 < x) :
    μ.real {ω | ∀ j, X j ω ≤ x} = ∏' j, (1 - q x j) := by
  let B := {ω | ∀ j, X j ω ≤ x}
  have hm : MeasurableSet B := by
    simp only [B, Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (h.meas j) measurable_const
  have he : B.indicator (1 : Ω → ℝ) =ᵐ[μ] fun ω => (0 : ℝ) ^ (above X x ω).ncard := by
    filter_upwards [finite_above h hx] with ω hω
    by_cases hb : ω ∈ B
    · have hzero : above X x ω = ∅ := by
        ext j
        simp only [above, mem_setOf_eq, mem_empty_iff_false, iff_false]
        exact not_lt_of_ge (hb j)
      simp [hb, hzero]
    · have hp : (above X x ω).Nonempty := by
        simp only [B, Set.mem_setOf_eq, not_forall, not_le] at hb
        exact hb
      simp [hb, zero_pow ((Set.ncard_pos hω).mpr hp).ne']
  have hzero := pgf h hx (s := 0) ⟨le_rfl, zero_le_one⟩
  change μ.real B = _
  rw [← integral_indicator_one hm, integral_congr_ae he, hzero]
  simp [sub_eq_add_neg]

private def hit (X : ℕ → Ω → ℝ) (x : ℝ) (j : ℕ) : Set Ω := {ω | x < X j ω}

private def others (X : ℕ → Ω → ℝ) (x : ℝ) (i : ℕ) : Set Ω :=
  ⋂ j, ⋂ (_ : j ≠ i), (hit X x j)ᶜ

omit [IsProbabilityMeasure μ] in
private theorem measurable_hit (x : ℝ) (j : ℕ) : MeasurableSet (hit X x j) :=
  measurableSet_lt measurable_const (h.meas j)

omit [IsProbabilityMeasure μ] in
private theorem measurable_others (x : ℝ) (i : ℕ) : MeasurableSet (others X x i) :=
  MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (measurable_hit h x j).compl

/- Separating one row from the sigma algebra generated by all the other rows. -/
omit [IsProbabilityMeasure μ] in
private theorem one_row (x : ℝ) (i : ℕ) (S : Set Ω)
    (hs : MeasurableSet[MeasurableSpace.comap (X i) inferInstance] S) :
    μ.real (S ∩ others X x i) = μ.real S * μ.real (others X x i) := by
  let m (j : ℕ) := MeasurableSpace.comap (X j) inferInstance
  have hd : Disjoint ({i} : Set ℕ) {j | j ≠ i} := by simp
  have hi := indep_iSup_of_disjoint (m := m)
    (fun j => (h.meas j).comap_le) h.indep.iIndep hd
  rw [iSup_singleton] at hi
  have hm : MeasurableSet[⨆ j ∈ ({j | j ≠ i} : Set ℕ), m j] (others X x i) := by
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
    have hjm : m j ≤ ⨆ k ∈ ({k | k ≠ i} : Set ℕ), m k := le_iSup₂_of_le j hj le_rfl
    exact hjm _ (MeasurableSet.compl (show MeasurableSet[m j] (hit X x j) from
      ⟨Set.Ioi x, measurableSet_Ioi, rfl⟩))
  simp only [measureReal_def, (Indep_iff _ _ _).mp hi S _ hs hm, ENNReal.toReal_mul]

private theorem one_hit (hx : 0 < x) (i : ℕ) :
    μ.real (hit X x i ∩ others X x i) =
      μ.real {ω | ∀ j, X j ω ≤ x} * (q x i / (1 - q x i)) := by
  have his : MeasurableSet[MeasurableSpace.comap (X i) inferInstance] (hit X x i) :=
    ⟨Set.Ioi x, measurableSet_Ioi, rfl⟩
  have hzero : {ω | ∀ j, X j ω ≤ x} = (hit X x i)ᶜ ∩ others X x i := by
    ext ω
    simp only [hit, others, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_iInter, not_lt]
    exact ⟨fun ha => ⟨ha i, fun j _ => ha j⟩, fun ha j => by
      by_cases hij : j = i
      · rw [hij]; exact ha.1
      · exact ha.2 j hij⟩
  have hq : μ.real (hit X x i) = q x i := h.tail x hx i
  rw [one_row h x i _ his, hzero, one_row h x i _ his.compl,
    measureReal_compl (measurable_hit h x i), measureReal_univ_eq_one, hq]
  have hne := (sub_pos.mpr (q_lt_one hx i)).ne'
  field_simp
  ring

/-- The second largest point is at most x precisely when any two indices
exceeding x coincide. This is the second displayed CDF of Section 4. -/
theorem second_cdf (hx : 0 < x) :
    μ.real {ω | ∀ i j, x < X i ω → x < X j ω → i = j} =
      (∏' j, (1 - q x j)) * (1 + ∑' j, q x j / (1 - q x j)) := by
  let B := {ω | ∀ j, X j ω ≤ x}
  let S := fun i => hit X x i ∩ others X x i
  have hm : ∀ i, MeasurableSet (S i) := fun i =>
    (measurable_hit h x i).inter (measurable_others h x i)
  have hs : ∀ i ω, ω ∈ S i ↔ x < X i ω ∧ ∀ j, j ≠ i → X j ω ≤ x := by
    intro i ω
    simp only [S, others, hit, mem_inter_iff, mem_compl_iff, mem_iInter, mem_setOf_eq, not_lt]
  have hpair : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun ω hi hj => ?_
    exact (not_lt_of_ge (((hs j ω).mp hj).2 i hij)) ((hs i ω).mp hi).1
  have hdis : Disjoint B (⋃ i, S i) := by
    refine Set.disjoint_left.mpr fun ω hb hh => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hh
    exact (not_lt_of_ge (hb i)) ((hs i ω).mp hi).1
  have heq : {ω | ∀ i j, x < X i ω → x < X j ω → i = j} = B ∪ ⋃ i, S i := by
    ext ω
    constructor
    · intro hw
      by_cases hb : ω ∈ B
      · exact Or.inl hb
      · simp only [B, mem_setOf_eq, not_forall, not_le] at hb
        obtain ⟨i, hi⟩ := hb
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, (hs i ω).mpr
          ⟨hi, fun j hji => le_of_not_gt fun hj => hji (hw j i hj hi)⟩⟩)
    · intro hw i j hi hj
      rcases hw with hb | hh
      · exact False.elim ((not_lt_of_ge (hb i)) hi)
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hh
        have hu := ((hs k ω).mp hk).2
        have hik : i = k := Classical.byContradiction fun hne => (not_lt_of_ge (hu i hne)) hi
        have hjk : j = k := Classical.byContradiction fun hne => (not_lt_of_ge (hu j hne)) hj
        exact hik.trans hjk.symm
  have hsum : μ.real (⋃ i, S i) = ∑' i, μ.real (S i) := by
    simp only [measureReal_def, measure_iUnion hpair hm,
      ENNReal.tsum_toReal_eq (fun i => measure_ne_top μ (S i))]
  have hsingle : ∀ i, μ.real (S i) = μ.real B * (q x i / (1 - q x i)) :=
    one_hit h hx
  have hB : μ.real B = ∏' j, (1 - q x j) := maximum_cdf h hx
  rw [heq, measureReal_union hdis (MeasurableSet.iUnion hm), hsum]
  simp_rw [hsingle]
  rw [tsum_mul_left, hB, mul_add, mul_one]


/-- Event that precisely k independent points are strictly above x. -/
def exactly (X : ℕ → Ω → ℝ) (x : ℝ) (k : ℕ) : Set Ω :=
  {ω | (above X x ω).Finite ∧ (above X x ω).ncard = k}

omit [IsProbabilityMeasure μ] in
private theorem measurable_exactly (x : ℝ) (k : ℕ) : MeasurableSet (exactly X x k) := by
  have heq : exactly X x k =
      ⋃ s : Finset ℕ, ⋃ (_ : s.card = k), {ω | above X x ω = (s : Set ℕ)} := by
    ext ω
    simp only [exactly, mem_setOf_eq, mem_iUnion]
    constructor
    · intro hw
      exact ⟨hw.1.toFinset, by simpa [← Set.ncard_coe_Finset] using hw.2,
        hw.1.coe_toFinset.symm⟩
    · rintro ⟨s, hs, hω⟩
      rw [hω, Set.ncard_coe_Finset]
      exact ⟨s.finite_toSet, hs⟩
  rw [heq]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => ?_
  have hset : {ω | above X x ω = (s : Set ℕ)} =
      ⋂ j, (if j ∈ s then hit X x j else (hit X x j)ᶜ) := by
    ext ω
    rw [mem_setOf_eq, Set.ext_iff, Set.mem_iInter]
    apply forall_congr'
    intro j
    by_cases hj : j ∈ s <;> simp [hj, above, hit]
  rw [hset]
  exact MeasurableSet.iInter fun j => by
    split
    · exact measurable_hit h x j
    · exact (measurable_hit h x j).compl

/-- The infinite product in equation (7) has the exact-count probabilities as coefficients. -/
theorem pgf_coefficients (hx : 0 < x) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasSum (fun k => μ.real (exactly X x k) * s ^ k)
      (∏' j, (1 + (s - 1) * q x j)) := by
  let f := fun k => (exactly X x k).indicator (fun _ => s ^ k)
  have hf : ∀ k, Integrable (f k) μ := fun k =>
    (integrable_const _).indicator (measurable_exactly h x k)
  have hsums : ∀ n : ℕ,
      (∫ ω, ∑ k ∈ Finset.range n, f k ω ∂μ) =
      ∑ k ∈ Finset.range n, μ.real (exactly X x k) * s ^ k := by
    intro n
    rw [integral_finset_sum _ (fun k _ => hf k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact integral_indicator_const _ (measurable_exactly h x k)
  have heval : ∀ (n : ℕ) (ω : Ω), (above X x ω).Finite →
      (∑ k ∈ Finset.range n, f k ω) =
      if (above X x ω).ncard < n then s ^ (above X x ω).ncard else 0 := by
    intro n ω hω
    simp [f, indicator, exactly, hω, Finset.sum_ite_eq]
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun k => mul_nonneg measureReal_nonneg (pow_nonneg hs.1 k)), ← pgf h hx hs]
  simp_rw [← hsums]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (integrable_finset_sum _ (fun k _ => hf k)).aestronglyMeasurable)
    (integrable_const _)
  · intro n
    filter_upwards [finite_above h hx] with ω hω
    rw [heval n ω hω]
    split
    · rw [Real.norm_of_nonneg (pow_nonneg hs.1 _)]
      exact pow_le_one₀ hs.1 hs.2
    · simp
  · filter_upwards [finite_above h hx] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (above X x ω).ncard] with n hn
    rw [heval n ω hω, if_pos hn]

/-- An arbitrary rank CDF is a finite sum of the corresponding PGF coefficients.
For r ≥ 1, fewer than r exceedances means the r-th largest point is at most x. -/
theorem rank_cdf (x : ℝ) (r : ℕ) :
    μ.real {ω | (above X x ω).Finite ∧ (above X x ω).ncard < r} =
      ∑ k ∈ Finset.range r, μ.real (exactly X x k) := by
  have heq : {ω | (above X x ω).Finite ∧ (above X x ω).ncard < r} =
      ⋃ k ∈ Finset.range r, exactly X x k := by
    ext ω
    simp only [exactly, mem_iUnion, Finset.mem_range, mem_setOf_eq]
    exact ⟨fun hw => ⟨_, hw.2, hw.1, rfl⟩, fun ⟨k, hk, hw, he⟩ => ⟨hw, he.symm ▸ hk⟩⟩
  rw [heq]
  refine measureReal_biUnion_finset ?_ (fun k _ => measurable_exactly h x k)
  exact fun i _ j _ hij => Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)

end Window.Extremes
