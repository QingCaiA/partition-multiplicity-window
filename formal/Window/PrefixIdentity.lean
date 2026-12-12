import Window.LocalData
import Window.BinTransfer

/-!
Exact prefix change of measure. Partition the sample space into the countably
many possible prefixes of J rows. For each one, conditioning on the total
fixes a tail sum independent of the given prefix.
-/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Window.BinTransfer
open Window.Local Window.RankWeak Window.RankTransfer
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : ℕ → Ω → ℝ}

private abbrev Cylinder (n : ℕ) := Fin (J n) → ℕ
private def vec (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Cylinder n :=
  fun i => rows E n i.val ω

private def valueSet {n : ℕ} (v : Cylinder n) : Set ℕ := {m | 0 < m ∧ ∃ j, v j = m}
private def offset {n : ℕ} (v : Cylinder n) : ℤ :=
  (n:ℤ) - ((∑ j : Fin (J n), (j.val+1) * v j : ℕ) : ℤ)

private def block (E : ℕ → Ω → ℝ) {n : ℕ} (v : Cylinder n) : Set Ω :=
  {ω | vec E n ω = v}

omit [MeasurableSpace Ω] in
private theorem bin_vec (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    prefixBins E n ω = valueSet (vec E n ω) := by
  ext m
  change (0 < m ∧ ∃ j < J n, _ = m) ↔ (0 < m ∧ ∃ j, vec E n ω j = m)
  exact and_congr_right fun _ =>
    ⟨fun ⟨j,hj,he⟩ => ⟨⟨j,hj⟩,he⟩, fun ⟨j,he⟩ => ⟨j.val,j.isLt,he⟩⟩

omit [MeasurableSpace Ω] in
private theorem offset_vec (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    offset (vec E n ω) = (n : ℤ) - frontSum E n ω := by
  unfold offset frontSum
  rw [Finset.sum_range]
  rfl

omit [MeasurableSpace Ω] in
private theorem split_size (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ω ∈ size E n ↔ ω ∈ event E n (J n) (offset (vec E n ω)) := by
  rw [offset_vec, size, Conditioning.sizeEvent_iff]
  change (∀ᶠ k in atTop, ∑ j ∈ Finset.range k, (j+1) * rows E n j ω = n) ↔
    ∀ᶠ k in atTop,
      ((∑ j ∈ Finset.Ico (J n) k, (j+1) * rows E n j ω : ℕ) : ℤ) =
        (n:ℤ) - frontSum E n ω
  apply eventually_congr
  filter_upwards [eventually_ge_atTop (J n)] with k hk
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  unfold frontSum
  omega

private theorem tail_meas {E : ℕ → Ω → ℝ} {n : ℕ}
    (h : ∀ j ≥ J n, Measurable (rows E n j)) (a : ℤ) :
    MeasurableSet (event E n (J n) a) := by
  unfold event
  simp_rw [eventually_atTop, setOf_exists, setOf_forall]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun l =>
    MeasurableSet.iInter fun _ => ?_
  refine measurableSet_eq_fun ?_ measurable_const
  exact (measurable_of_countable (fun z : ℕ => (z:ℤ))).comp
    (Finset.measurable_sum (Finset.Ico (J n) l) (f := fun j ω => (j+1) * rows E n j ω)
      fun j hj => measurable_const.mul (h j (Finset.mem_Ico.mp hj).1))

omit [IsProbabilityMeasure μ] in
private theorem block_meas (h : UnitRows μ E) {n : ℕ} (v : Cylinder n) :
    MeasurableSet (block E v) :=
  (measurable_pi_lambda (vec E n) (fun j => Conditioning.row_measurable h.scaled _ j.val))
    (measurableSet_singleton v)

omit [IsProbabilityMeasure μ] in
private theorem mass_block (h : UnitRows μ E) {n : ℕ} (v : Cylinder n) :
    μ.real (block E v ∩ size E n) =
      μ.real (block E v) * μ.real (event E n (J n) (offset v)) := by
  have he : block E v ∩ size E n = block E v ∩ event E n (J n) (offset v) := by
    ext ω
    simp only [mem_inter_iff, split_size]
    exact and_congr_right fun hω => by rw [show vec E n ω = v from hω]
  let m (j : ℕ) := MeasurableSpace.comap (rows E n j) inferInstance
  have hr : ∀ j, Measurable (rows E n j) := Conditioning.row_measurable h.scaled _
  have hind : iIndepFun (rows E n) μ := Conditioning.row_independent h.scaled _
  have hd : Disjoint {j | j < J n} {j | J n ≤ j} := Set.disjoint_left.mpr
    fun j h₁ h₂ => (not_lt_of_ge (show J n ≤ j from h₂)) h₁
  have hi := indep_iSup_of_disjoint (m := m) (fun j => (hr j).comap_le) hind.iIndep hd
  have hA : MeasurableSet[⨆ j ∈ {j | j < J n}, m j] (block E v) := by
    have hEq : block E v = ⋂ j : Fin (J n), {ω | rows E n j.val ω = v j} := by
      ext ω
      simp only [block,mem_setOf_eq, mem_iInter, funext_iff, vec]
    rw [hEq]
    refine MeasurableSet.iInter fun j => ?_
    have hle : m j.val ≤ ⨆ k ∈ {j | j < J n}, m k := le_iSup₂_of_le j.val j.isLt le_rfl
    exact hle _ ⟨{v j},measurableSet_singleton _,rfl⟩
  have hB : MeasurableSet[⨆ j ∈ {j | J n ≤ j}, m j] (event E n (J n) (offset v)) := by
    refine @tail_meas Ω (⨆ j ∈ {j | J n ≤ j}, m j) E n (fun j hj => ?_) _
    have hle : m j ≤ ⨆ k ∈ {j | J n ≤ j}, m k := le_iSup₂_of_le j hj le_rfl
    exact fun s hs => hle _ ⟨s,hs,rfl⟩
  rw [he]
  simp only [measureReal_def, (Indep_iff _ _ _).mp hi _ _ hA hB, ENNReal.toReal_mul]

omit [IsProbabilityMeasure μ] in
private theorem block_integral (h : UnitRows μ E) {n : ℕ} {ν : Measure Ω}
    (g : Cylinder n → ℝ) (hi : Integrable (fun ω => g (vec E n ω)) ν) :
    (∫ ω, g (vec E n ω) ∂ν) = ∑' v : Cylinder n, ν.real (block E v) * g v := by
  have hu : ⋃ v : Cylinder n, block E v = univ := by
    ext ω
    exact iff_of_true (mem_iUnion.mpr ⟨vec E n ω,rfl⟩) (mem_univ _)
  have hd : Pairwise (Function.onFun Disjoint (fun v : Cylinder n => block E v)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj =>
      hij ((show vec E n ω = i from hi).symm.trans hj)
  rw [← setIntegral_univ, ← hu, integral_iUnion (block_meas h) hd hi.integrableOn]
  apply tsum_congr
  intro v
  have he : EqOn (fun ω => g (vec E n ω)) (fun _ => g v) (block E v) :=
    fun _ hω => congrArg g hω
  rw [setIntegral_congr_fun (block_meas h v) he, setIntegral_const, smul_eq_mul]

/-- Each likelihood is the ratio of the tail probability at the shifted size
    to the unconditioned size mass. The integrability input ensures the global
    weighted observable is summable in the block decomposition. -/
theorem prefix_identity (h : UnitRows μ E)
    (hL : ∀ᶠ n in atTop, MemLp (fun ω => ratio μ E n ω - 1) 2 μ) :
    PrefixIdentity μ E (ratio μ E) := by
  filter_upwards [hL] with n hn
  rintro f ⟨C,hC⟩
  let r := fun v : Cylinder n => μ.real (event E n (J n) (offset v)) / μ.real (size E n)
  let g := fun v : Cylinder n => f (valueSet v)
  have he (ω : Ω) : f (prefixBins E n ω) = g (vec E n ω) := by
    rw [bin_vec]
  have hr (ω : Ω) : ratio μ E n ω = r (vec E n ω) := by
    unfold r
    rw [offset_vec]
    rfl
  have hratio : MemLp (ratio μ E n) 2 μ := by
    have hh := hn.add (memLp_const (1 : ℝ))
    have hh' : ((fun ω => ratio μ E n ω - 1) + (fun _ => (1:ℝ))) = ratio μ E n := by
      funext ω
      simp
    rw [hh'] at hh
    exact hh
  have hf : MemLp (fun ω => f (prefixBins E n ω)) 2 μ :=
    MemLp.of_bound (prefix_meas h n f).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hC _)
  have hi : Integrable (fun ω => ratio μ E n ω * f (prefixBins E n ω)) μ :=
    hratio.integrable_mul hf
  simp_rw [he, hr] at hi ⊢
  simp_rw [he] at hf
  rw [block_integral h g (hf.integrable (by norm_num)).integrableOn,
    block_integral h (fun v => r v * g v) hi, ← tsum_div_const]
  apply tsum_congr
  intro v
  rw [measureReal_restrict_apply (block_meas h v), mass_block h v]
  unfold r
  ring

end Window.BinTransfer
