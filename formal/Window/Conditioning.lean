import Window.Model
import Window.ExponentialMoments

/-! Conditional uniformity for the infinite geometric model (paper §1).

Event "size n" is the disjoint union over all unordered partitions of n of the
corresponding full sequences of multiplicities, zeros included. All rows are
indexed from zero, so row i concerns part i+1. No cutoff or finite sampling
assumption is imposed. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators
namespace Window.Conditioning
open Window.Extremes

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ} {t : ℝ} {n : ℕ}

def row (t : ℝ) (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) := ⌊X i ω / t⌋₊

theorem finite_rows (h : ScaledExponentials μ X) (ht : 0 < t) :
    ∀ᵐ ω ∂μ, {i | row t X i ω ≠ 0}.Finite := by
  filter_upwards [finite_above h (half_pos ht), positive_ae h] with ω hω hpos
  refine hω.subset fun i hi => ?_
  have hm : 1 ≤ ⌊X i ω / t⌋₊ := Nat.one_le_iff_ne_zero.mpr hi
  rw [Nat.le_floor_iff (div_nonneg (hpos i).le ht.le), Nat.cast_one, le_div_iff₀ ht, one_mul] at hm
  exact (half_lt_self ht).trans_le hm

omit [IsProbabilityMeasure μ] in
theorem row_independent (h : ScaledExponentials μ X) (t : ℝ) :
    iIndepFun (row t X) μ := by
  exact h.indep.comp (fun _ (x : ℝ) => ⌊x / t⌋₊) (fun _ => (Nat.floor_mono (R := ℝ)).measurable.comp (measurable_id.div_const t))

omit [IsProbabilityMeasure μ] in
theorem row_measurable (h : ScaledExponentials μ X) (t : ℝ) (i : ℕ) :
    Measurable (row t X i) := by
  exact (Nat.floor_mono (R := ℝ)).measurable.comp ((h.meas i).div_const t)

theorem closed_tail (h : ScaledExponentials μ X) (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | x ≤ X i ω} = q x i := by
  have ho : μ.real {ω | x < X i ω} = q x i := by
    rcases hx.eq_or_lt with rfl|hx'
    · have he : {ω | 0 < X i ω} =ᵐ[μ] univ := by
        filter_upwards [positive_ae h] with ω hw
        exact propext (iff_of_true (hw i) (mem_univ ω))
      rw [measureReal_congr he]
      simp [q]
    exact h.tail x hx' i
  rw [← ho]
  change μ.real (X i ⁻¹' Ici x) = μ.real (X i ⁻¹' Ioi x)
  rw [← map_measureReal_apply (h.meas i) measurableSet_Ici,
    ← map_measureReal_apply (h.meas i) measurableSet_Ioi, row_law h]
  have hat : expMeasure ((i:ℝ)+1) {x} = 0 :=
    withDensity_absolutelyContinuous volume (gammaPDF 1 ((i : ℝ) + 1)) (measure_singleton x)
  exact (measureReal_congr (Ioi_ae_eq_Ici' hat)).symm

theorem row_mass (h : ScaledExponentials μ X) (ht : 0 < t) (i m : ℕ) :
    μ.real {ω | row t X i ω = m} =
      (1 - q t i) * Real.exp (-t * (((i + 1) * m : ℕ) : ℝ)) := by
  have he : {ω | row t X i ω = m} =ᵐ[μ]
      {ω | (m:ℝ) * t ≤ X i ω} \ {ω | (m+1:ℝ) * t ≤ X i ω} := by
    filter_upwards [positive_ae h] with ω hw
    apply propext
    change ⌊X i ω / t⌋₊ = m ↔ (m:ℝ)*t ≤ X i ω ∧ ¬ (m+1:ℝ)*t ≤ X i ω
    simp only [Nat.floor_eq_iff (div_nonneg (hw i).le ht.le),
      le_div_iff₀ ht, div_lt_iff₀ ht, not_le]
  have hsub : {ω | (m+1:ℝ) * t ≤ X i ω} ⊆ {ω | (m:ℝ) * t ≤ X i ω} :=
    fun ω hw => le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht.le) hw
  rw [measureReal_congr he, measureReal_diff hsub (measurableSet_le measurable_const (h.meas i)),
    closed_tail h i (by positivity), closed_tail h i (by positivity)]
  unfold q
  push_cast
  rw [show -((i:ℝ)+1)*((m+1:ℝ)*t) = -((i:ℝ)+1)*t + -t*((i+1:ℝ)*m) by ring,
    show -((i:ℝ)+1)*((m:ℝ)*t) = -t*((i+1:ℝ)*m) by ring, Real.exp_add]
  ring

def count (a : Nat.Partition n) (j : ℕ) : ℕ := a.parts.count (j+1)

theorem size_identity (a : Nat.Partition n) (k : ℕ) (hk : n ≤ k) :
    ∑ i ∈ Finset.range k, (i+1) * count a i = n := by
  have aux : ∀ s : Multiset ℕ, (∀ j ∈ s, 0 < j ∧ j ≤ k) →
      ∑ i ∈ Finset.range k, (i+1) * s.count (i+1) = s.sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      intro h
      have ha := h a (by simp)
      have hs := ih fun j hj => h j (by simp [hj])
      cases a with
      | zero => omega
      | succ b =>
        have hb : b ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        simp only [Multiset.count_cons, Nat.succ_inj, mul_add, Finset.sum_add_distrib,
          hs, Multiset.sum_cons, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', if_pos hb]
        omega
  rw [← a.parts_sum] at hk
  exact (aux a.parts (fun j hj => ⟨a.parts_pos hj,
    (Multiset.le_sum_of_mem hj).trans hk⟩)).trans a.parts_sum

def atom (t : ℝ) (X : ℕ → Ω → ℝ) (a : Nat.Partition n) : Set Ω :=
  ⋂ j : ℕ, row t X j ⁻¹' {count a j}

def sizeEvent (t : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) : Set Ω :=
  ⋃ a : Nat.Partition n, atom t X a

def normalizer (t : ℝ) := Real.exp (∑' j, Real.log (1 - q t j))

theorem normalizer_prod (ht : 0 < t) :
    HasProd (fun j => 1 - q t j) (normalizer t) := by
  refine Real.hasProd_of_hasSum_log (fun i => sub_pos.mpr (q_lt_one ht i)) ?_
  apply Summable.hasSum
  simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable (summable_q ht).neg

theorem atom_mass (h : ScaledExponentials μ X) (ht : 0 < t) (a : Nat.Partition n) :
    μ.real (atom t X a) = normalizer t * Real.exp (-t*n) := by
  let event (j : ℕ) := row t X j ⁻¹' {count a j}
  let front (k : ℕ) := ⋂ j ∈ Finset.range k, event j
  have hm : ∀ i, MeasurableSet (event i) :=
    fun i => (row_measurable h t i) (measurableSet_singleton _)
  have hf : ∀ k, MeasurableSet (front k) :=
    fun k => MeasurableSet.biInter (Finset.countable_toSet _) (fun i _ => hm i)
  have ha : Antitone front := by
    intro k l hkl ω hw
    exact mem_iInter₂.mpr fun i hi =>
      mem_iInter₂.mp hw i (Finset.range_mono hkl hi)
  have hi : (⋂ k, front k) = atom t X a := by
    ext ω
    exact ⟨fun hw => mem_iInter.mpr (fun i =>
      mem_iInter₂.mp (mem_iInter.mp hw (i+1)) i (Finset.mem_range.mpr (by omega))),
      fun hw => mem_iInter.mpr (fun _ => mem_iInter₂.mpr fun i _ => mem_iInter.mp hw i)⟩
  have lim := tendsto_measure_iInter_atTop (μ := μ)
    (fun k => (hf k).nullMeasurableSet) ha ⟨0,measure_ne_top μ _⟩
  rw [hi] at lim
  have lim' : Tendsto (fun k => μ.real (front k)) atTop (𝓝 (μ.real (atom t X a))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp lim
  refine tendsto_nhds_unique lim' (((normalizer_prod ht).tendsto_prod_nat.mul_const
    (Real.exp (-t*n))).congr' ?_)
  filter_upwards [eventually_ge_atTop n] with k hk
  have hc := iIndepFun_iff_measure_inter_preimage_eq_mul.mp (row_independent h t)
    (Finset.range k) (sets := fun i => {count a i}) (fun _ _ => measurableSet_singleton _)
  have hf' : μ.real (front k) = ∏ i ∈ Finset.range k, μ.real {ω | row t X i ω = count a i} := by
    unfold Measure.real front event
    rw [hc, ENNReal.toReal_prod]
    rfl
  simp_rw [hf', row_mass h ht]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, ← Nat.cast_sum,
    size_identity a k hk]

omit [MeasurableSpace Ω] in
theorem atom_disjoint (t : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (fun a : Nat.Partition n => atom t X a)) := by
  intro a b hne
  apply Set.disjoint_left.mpr
  intro ω ha hb
  apply hne
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro i
  cases i with
  | zero =>
    have h₁ : 0 ∉ a.parts := fun e => by have := a.parts_pos e; omega
    have h₂ : 0 ∉ b.parts := fun e => by have := b.parts_pos e; omega
    simp [Multiset.count_eq_zero.mpr h₁, Multiset.count_eq_zero.mpr h₂]
  | succ j =>
    have h₁ : row t X j ω = count a j := mem_iInter.mp ha j
    have h₂ : row t X j ω = count b j := mem_iInter.mp hb j
    exact h₁.symm.trans h₂

theorem size_mass (h : ScaledExponentials μ X) (ht : 0 < t) (n : ℕ) :
    μ.real (sizeEvent t X n) =
      Fintype.card (Nat.Partition n) * (normalizer t * Real.exp (-t*n)) := by
  have hm : ∀ a : Nat.Partition n, MeasurableSet (atom t X a) :=
    fun a => MeasurableSet.iInter fun j =>
      (row_measurable h t j) (measurableSet_singleton _)
  rw [sizeEvent, measureReal_iUnion_fintype (atom_disjoint t X n) hm]
  simp [atom_mass h ht]

theorem conditional_uniform (h : ScaledExponentials μ X) (ht : 0 < t) (a : Nat.Partition n) :
    0 < μ.real (sizeEvent t X n) ∧
      μ.real (atom t X a ∩ sizeEvent t X n) / μ.real (sizeEvent t X n) =
        1 / (Fintype.card (Nat.Partition n) : ℝ) := by
  have hs : atom t X a ⊆ sizeEvent t X n := subset_iUnion (atom t X) a
  have hc : (0:ℝ) < Fintype.card (Nat.Partition n) := by exact_mod_cast Fintype.card_pos
  have hz : 0 < normalizer t := Real.exp_pos _
  rw [inter_eq_self_of_subset_left hs, size_mass h ht, atom_mass h ht]
  exact ⟨by positivity, by field_simp; ring⟩

/-- A multiplicity vector of finite length expands to a multiset of positive parts. -/
private def expand (f : ℕ → ℕ) (k : ℕ) : Multiset ℕ :=
  ∑ i ∈ Finset.range k, Multiset.replicate (f i) (i+1)

private theorem expand_sum (f : ℕ → ℕ) (k : ℕ) :
    (expand f k).sum = ∑ i ∈ Finset.range k, (i+1) * f i := by
  induction k with
  | zero => simp [expand]
  | succ k ih =>
    unfold expand at *
    rw [Finset.sum_range_succ, Multiset.sum_add, ih, Finset.sum_range_succ]
    simp [Multiset.sum_replicate, Nat.mul_comm]

private theorem expand_count (f : ℕ → ℕ) (k j : ℕ) :
    (expand f k).count (j+1) = if j < k then f j else 0 := by
  induction k with
  | zero => simp [expand]
  | succ k ih =>
    unfold expand at *
    rw [Finset.sum_range_succ, Multiset.count_add, ih, Multiset.count_replicate]
    by_cases h : j = k
    · subst j
      simp
    · simp only [Nat.succ_inj, if_neg (Ne.symm h), add_zero]
      split_ifs <;> omega

private theorem expand_pos (f : ℕ → ℕ) (k : ℕ) : 0 ∉ expand f k := by
  induction k with
  | zero => simp [expand]
  | succ k ih =>
    unfold expand at *
    rw [Finset.sum_range_succ]
    simp [ih, Multiset.mem_replicate]

/- The event used above is exactly that the partial sums of the weighted
rows stabilize at n. This is pointwise, including on exceptional samples. -/
omit [MeasurableSpace Ω] in
theorem sizeEvent_iff (t : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ω ∈ sizeEvent t X n ↔
      ∀ᶠ k in atTop, ∑ i ∈ Finset.range k, (i+1) * row t X i ω = n := by
  rw [sizeEvent, mem_iUnion]
  constructor
  · rintro ⟨a,ha⟩
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (Finset.sum_congr rfl (fun i _ =>
      congrArg ((i+1) * ·) (show row t X i ω = count a i from mem_iInter.mp ha i))).trans
      (size_identity a k hk)
  · intro h
    obtain ⟨k,hk⟩ := eventually_atTop.1 h
    let f := fun i => row t X i ω
    have hzero : ∀ i, k ≤ i → f i = 0 := by
      intro i hi
      have e := hk (i+1) (by omega)
      rw [Finset.sum_range_succ, hk i hi] at e
      have hz : (i+1)*row t X i ω = 0 := by omega
      exact (Nat.mul_eq_zero.mp hz).resolve_left (Nat.succ_ne_zero i)
    let a : Nat.Partition n := ⟨expand f k, fun {i} hi =>
      Nat.pos_of_ne_zero (fun e => expand_pos f k (e ▸ hi)), (expand_sum f k).trans (hk k le_rfl)⟩
    refine ⟨a,mem_iInter.mpr fun i => ?_⟩
    change f i = (expand f k).count (i+1)
    rw [expand_count]
    split
    · rfl
    · exact hzero i (by omega)

end Window.Conditioning
