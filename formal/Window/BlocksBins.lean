import Window.BlocksRank
import Window.JointData

/-! Reconstruct the rank phase from occupied-bin sets. The rule is defined
on all sets and uses zero on infinite inputs. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Classical
namespace Window.Blocks
open Window.Model Window.UnitModel Window.Deletion Window.Fourier Window.Vague
variable {r n : ℕ}

private def finiteRank (n : ℕ) (S : Finset ℕ) (i : ℕ) :=
  t n * (((S.sort (· ≥ ·))[i]?.getD 0 : ℕ) : ℝ)

private def value (b : Fin r → ℝ) (n : ℕ) (S : Finset ℕ) :=
  ∑ i, b i * finiteRank n S i.val

def binPhase (b : Fin r → ℝ) (n : ℕ) (S : Set ℕ) :=
  if h : S.Finite then value b n h.toFinset else 0

theorem wave_partition (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : Fin r → ℝ)
    {n : ℕ} (q : Nat.Partition n) :
    wave (binPhase b n (occupied q)) = Joint.rankSignal p b q := by
  rw [binPhase,dif_pos (occupied q).finite_toSet,Finset.finite_toSet_toFinset]
  rfl

theorem binPhase_meas (b : Fin r → ℝ) (n : ℕ) :
    Measurable (fun ω => binPhase b n (RankWeak.bins E n ω)) := by
  let B := RankWeak.bins E n
  have hfin : MeasurableSet {ω | (B ω).Finite} := by
    have he : {ω | (B ω).Finite} = ⋃ S : Finset ℕ, {ω | B ω = (S : Set ℕ)} := by
      ext ω
      simp only [mem_setOf_eq,mem_iUnion]
      exact ⟨fun h => ⟨h.toFinset,h.coe_toFinset.symm⟩,
        fun ⟨s,hs⟩ => hs.symm ▸ s.finite_toSet⟩
    rw [he]
    exact MeasurableSet.iUnion fun _ => RankWeak.bins_eq_meas unit_rows n _
  intro U _
  let T := ⋃ S : Finset ℕ, ⋃ (_ : value b n S ∈ U), {ω | B ω = (S : Set ℕ)}
  have hT : MeasurableSet T := MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => RankWeak.bins_eq_meas unit_rows n _
  have heq : (fun ω => binPhase b n (B ω)) ⁻¹' U =
      T ∪ ({ω | (B ω).Finite}ᶜ ∩ { _ω : ℕ → ℝ | 0 ∈ U}) := by
    ext ω
    simp only [mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,mem_setOf_eq,T,mem_iUnion]
    by_cases h : (B ω).Finite
    · rw [binPhase,dif_pos h]
      constructor
      · intro hu
        exact Or.inl ⟨h.toFinset,hu,h.coe_toFinset.symm⟩
      · rintro (⟨s,hs,he⟩|⟨hf,_⟩)
        · have eq : h.toFinset = s := Finset.coe_injective (h.coe_toFinset.trans he)
          rw [eq]
          exact hs
        · exact (hf h).elim
    · rw [binPhase,dif_neg h]
      constructor
      · exact fun hu => Or.inr ⟨h,hu⟩
      · rintro (⟨s,_,he⟩|⟨_,hu⟩)
        · exact (h (he.symm ▸ s.finite_toSet)).elim
        · exact hu
  rw [show (fun ω => binPhase b n (RankWeak.bins E n ω)) ⁻¹' U = _ from heq]
  refine hT.union (hfin.compl.inter ?_)
  by_cases hh : (0:ℝ) ∈ U <;> simp [hh]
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

private theorem sorted_ordered (x : Vague.Seq 2) (hx : noTies x) :
    Ordered (sorted x) := by
  refine ⟨sorted_nonneg _, fun i j hij hj => ?_⟩
  have hle := sorted_antitone (by norm_num) x hx hij.le
  have hi := hj.trans_le hle
  have si := selectedIndex_spec hi
  have sj := selectedIndex_spec hj
  refine lt_of_le_of_ne hle fun heq => hij.ne ?_
  have hsame := hx (si.2.symm ▸ hi : 0 < x (selectedIndex x i))
    (sj.2.symm ▸ hj : 0 < x (selectedIndex x j)) (si.2.trans (heq.symm.trans sj.2.symm))
  exact si.1.symm.trans ((congrArg (rank x) hsame).trans sj.1)

private theorem fin_zero {S : Finset ℕ} {i : ℕ} (hi : S.card ≤ i) :
    finiteRank n S i = 0 := by
  simp [finiteRank, List.getElem?_eq_none (show (S.sort (· ≥ ·)).length ≤ i by simpa using hi)]

private theorem finite_ordered {n : ℕ} (hn : 0 < n) (q : Finset ℕ) :
    Ordered (finiteRank n q) := by
  refine ⟨fun i => mul_nonneg (Model.t_pos hn).le (Nat.cast_nonneg _), ?_⟩
  intro i j hij hj
  have ht : j < q.card :=
    lt_of_not_ge (fun h => hj.ne' (fin_zero h))
  let l := q.sort (· ≥ ·)
  have hj' : j < l.length := by simpa [l] using ht
  have hi' := hij.trans hj'
  have hlt : l[j] < l[i] := (List.pairwise_iff_getElem.mp
    (Finset.sort_sorted_gt q)) i j hi' hj' hij
  unfold finiteRank
  rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hi']
  exact (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlt) (Model.t_pos hn))

private theorem finite_values {n : ℕ} (q : Finset ℕ) {v : ℝ} (hv : 0 < v) :
    (∃ j, finiteRank n q j = v) ↔ ∃ m ∈ q, (m : ℝ) * Model.t n = v := by
  let l := q.sort (· ≥ ·)
  constructor
  · rintro ⟨j,hj⟩
    have hj' : j < q.card :=
      lt_of_not_ge (fun h => hv.ne ((fin_zero h).symm.trans hj))
    have hlen : j < l.length := by simpa [l] using hj'
    refine ⟨l[j], (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlen), ?_⟩
    unfold finiteRank at hj
    rw [List.getElem?_eq_getElem hlen] at hj
    rw [mul_comm]
    exact hj
  · rintro ⟨m,hm,hv'⟩
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hm)
    refine ⟨j, ?_⟩
    unfold finiteRank
    rw [List.getElem?_eq_getElem hj, he, mul_comm]
    exact hv'


theorem wave_prefix (b : Fin r → ℝ) (hn : 0 < n) (ω : ℕ → ℝ) :
    wave (binPhase b n (BinTransfer.prefixBins E n ω)) =
      wave (rankPhase b n (RankTransfer.J n) ω) := by
  let S := BinTransfer.prefixBins E n ω
  let l := RankTransfer.J n
  let x := RankTransfer.row E ω
  let y := distinctRow l (t n) x
  have hm : ∀ m : ℕ, m ∈ S ↔ 0 < m ∧ ∃ j < l, ⌊x j / t n⌋₊ = m := fun _ => Iff.rfl
  have hfin : S.Finite := by
    refine ((Finset.range l).finite_toSet.image (fun j => ⌊x j / t n⌋₊)).subset ?_
    intro m h
    obtain ⟨_,j,hj,he⟩ := (hm m).mp h
    exact ⟨j,Finset.mem_range.mpr hj,he⟩
  have hmem : Memℓp y 2 := by
    refine Memℓp.of_exponent_ge (memℓp_zero ?_) (bot_le : (0:ℝ≥0∞) ≤ 2)
    refine (Finset.range l).finite_toSet.subset fun i hi => ?_
    exact Finset.mem_range.mpr (distinctRow_nonzero (show distinctRow l (t n) x i ≠ 0 from hi)).1
  let z : Vague.Seq 2 := ⟨y,hmem⟩
  have ht : noTies z := distinctRow_noTies l (t n) x
  have heq : finiteRank n hfin.toFinset = rankValue n l ω := by
    apply order_unique (finite_ordered hn _) (sorted_ordered z ht)
    intro v hv
    rw [finite_values _ hv]
    constructor
    · rintro ⟨m,hmb,hmv⟩
      obtain ⟨_,j,hj,he⟩ := (hm m).mp (hfin.mem_toFinset.mp hmb)
      have he' : rounded (t n) (x j) = v := by rw [rounded,he,hmv]
      obtain ⟨i,hi,_⟩ := (distinctRow_exact (J := l) (t := t n) (x := x) hv).mpr ⟨j,hj,he'⟩
      have hi' : z i = v := hi
      exact ⟨rank z i,(sorted_at_rank (by norm_num) z ht (hi'.symm ▸ hv)).trans hi'⟩
    · rintro ⟨i,hi⟩
      have he := (selectedIndex_spec (show 0 < sorted z i from hi.symm ▸ hv)).2.trans hi
      let j := selectedIndex z i
      have hj : distinctRow l (t n) x j = v := he
      have hj' := distinctRow_nonzero (hj.trans_ne hv.ne')
      have hf := hj'.2.1.symm.trans hj
      let m := ⌊x j / t n⌋₊
      have hp : 0 < m := Nat.pos_of_ne_zero (fun h0 => by
        change (m:ℝ) * t n = v at hf
        rw [h0,Nat.cast_zero,zero_mul] at hf
        exact hv.ne hf)
      exact ⟨m,hfin.mem_toFinset.mpr ((hm m).mpr ⟨hp,j,hj'.1,rfl⟩),hf⟩
  rw [wave_rankPhase,binPhase,dif_pos hfin,value,heq]

end Window.Blocks
