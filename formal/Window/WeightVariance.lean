import Window.Series
import Window.FourierProduct

/-!
# Variance of the actual infinite partition weights

For a single row we integrate its square as a sum of odd multiples of
tail indicators. The variance of each finite partial weight follows by
independence. Monotone convergence of the weights and their squares then
identifies the analytic series with the full probabilistic variance.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace Window.WeightVariance
open Window.Model Window.Local Window.PrefixVariance
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : ℕ → Ω → ℝ} {n : ℕ}

private theorem weighted {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * Extremes.q x j)
      (Real.exp x / (Real.exp x - 1)^2) := by
  let y := Real.exp (-x)
  have hy : ‖y‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hs : HasSum (fun j : ℕ => ((j+1 : ℕ) : ℝ) * y^(j+1)) (y/(1-y)^2) := by
    apply (hasSum_nat_add_iff (f := fun i : ℕ => (i : ℝ) * y^i) 1).mpr
    simpa using hasSum_coe_mul_geometric_of_norm_lt_one hy
  convert hs using 1
  · funext j
    dsimp [y, Extremes.q]
    rw [← Real.exp_nat_mul, Nat.cast_succ]
    ring_nf
  · dsimp [y]
    rw [Real.exp_neg]
    have he := Real.exp_pos x
    have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
    field_simp
    ring

private theorem odd_sum (m : ℕ) :
    (∑ k ∈ Finset.range m, (2*((k:ℝ)+1)-1)) = (m:ℝ)^2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem row_square (hE : RankWeak.UnitRows μ E) (hn : 0 < n) (j : ℕ) :
    (∫ ω, ((rows E n j ω : ℝ) ^ 2) ∂μ) =
      2 * (Real.exp (t n * ((j:ℝ)+1)) / (Real.exp (t n * ((j:ℝ)+1)) - 1)^2) -
        1 / (Real.exp (t n * ((j:ℝ)+1)) - 1) := by
  let a := t n * ((j:ℝ) + 1)
  have ht := t_pos hn
  have ha : 0 < a := by unfold a; positivity
  let A := fun k : ℕ => {ω | k+1 ≤ rows E n j ω}
  let F := fun k : ℕ => (A k).indicator (fun _ => 2 * ((k:ℝ)+1) - 1)
  have hm : ∀ k, MeasurableSet (A k) := fun k =>
    measurableSet_le measurable_const (Conditioning.row_measurable hE.scaled (t n) j)
  have hf : ∀ k, Integrable (F k) μ := fun k => (integrable_const _).indicator (hm k)
  have hS : HasSum (fun k => ∫ ω, F k ω ∂μ)
      (2 * (Real.exp a / (Real.exp a - 1)^2) - 1 / (Real.exp a - 1)) := by
    refine (((weighted ha).mul_left 2).sub (Localization.hasSum_q ha)).congr_fun fun k => ?_
    have he : A k =ᵐ[μ] {ω | ((k:ℝ)+1)*t n ≤ RankTransfer.row E ω j} := by
      filter_upwards [Extremes.positive_ae hE.scaled] with ω hw
      apply propext
      change k+1 ≤ ⌊RankTransfer.row E ω j / t n⌋₊ ↔ _
      rw [Nat.le_floor_iff (div_nonneg (hw j).le ht.le), Nat.cast_succ, le_div_iff₀ ht]
      rfl
    have hq : μ.real (A k) = Extremes.q a k := by
      rw [measureReal_congr he]
      refine (Conditioning.closed_tail hE.scaled j
        (show 0 ≤ ((k:ℝ)+1) * t n by positivity)).trans ?_
      unfold Extremes.q a
      congr 1
      ring
    dsimp only [F]
    rw [integral_indicator_const _ (hm k), smul_eq_mul, hq]
    ring
  have hs : Summable (fun k => ∫ ω, ‖F k ω‖ ∂μ) := by
    have hv : ∀ k ω, ‖F k ω‖ = F k ω := by
      intro k ω
      by_cases hk : ω ∈ A k
      · unfold F
        rw [Set.indicator_of_mem hk, Real.norm_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      · simp [F,hk]
    simp_rw [hv]
    exact hS.summable
  have hy : (fun ω => (rows E n j ω : ℝ)^2) = fun ω => ∑' k, F k ω := by
    funext ω
    let m := rows E n j ω
    rw [tsum_eq_sum (s := Finset.range m)]
    · have hh : ∀ k ∈ Finset.range m, F k ω = 2 * ((k:ℝ)+1) - 1 := by
        intro k hk
        have hw : ω ∈ A k := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
        simp [F, hw]
      rw [Finset.sum_congr rfl hh, odd_sum]
    · intro k hk
      have hw : ω ∉ A k := fun hmem => hk (Finset.mem_range.mpr hmem)
      simp [F, hw]
  rw [hy, ← integral_tsum_of_summable_integral_norm hf hs]
  exact hS.tsum_eq

theorem row_variance (hE : RankWeak.UnitRows μ E) (hn : 0 < n)
    {start j : ℕ} (hj : start ≤ j) :
    variance (PrefixVariance.term E n j) μ = ∑' k, Series.term n start 2 j k := by
  have ht := t_pos hn
  let a := t n * ((j:ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  have hs : (∑' k, Series.term n start 2 j k) =
      ((j:ℝ) + 1)^2 * (Real.exp a / (Real.exp a - 1)^2) := by
    rw [← (weighted ha).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [Series.term, if_neg (not_lt.mpr hj), Extremes.q, a,
      show 2 - 1 = 1 by decide, pow_one]
    ring_nf
  rw [hs, variance_def' (term_L2 hE hn j), term_mean hE hn j]
  simp only [Pi.pow_apply, PrefixVariance.term, mul_pow]
  rw [integral_const_mul, row_square hE hn j]
  unfold a
  have hpos := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  unfold a at hpos
  field_simp
  ring

private def portion (E : ℕ → Ω → ℝ) (n start l : ℕ) : Ω → ℝ :=
  ∑ j ∈ Finset.Ico start l, PrefixVariance.term E n j

private def truncatedMean (n start : ℕ) :=
  ∑' j : ℕ, if j < start then 0 else GeometricMean.summand (t n) j

private theorem cut_range (start l : ℕ) :
    Finset.Ico start l = (Finset.range l).filter (fun j => start ≤ j) := by
  ext i
  simp [and_comm]

private theorem mean_limit (hE : RankWeak.UnitRows μ E) (hn : 0 < n) (start : ℕ) :
    Tendsto (fun l => ∫ ω, portion E n start l ω ∂μ) atTop (𝓝 (truncatedMean n start)) := by
  have ht := t_pos hn
  have hpos (j) : 0 ≤ GeometricMean.summand (t n) j :=
    div_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  have hs : Summable (fun j => if j < start then 0 else GeometricMean.summand (t n) j) :=
    Summable.of_nonneg_of_le (fun j => by split <;> simp [hpos])
      (fun j => by split <;> simp [hpos]) (GeometricMean.swap ht).1
  refine hs.hasSum.tendsto_sum_nat.congr (fun l => ?_)
  simp only [portion, Finset.sum_apply]
  rw [integral_finset_sum _ (fun j _ => (term_L2 hE hn j).integrable one_le_two),
    cut_range, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [term_mean hE hn j]
  simp only [GeometricMean.summand, ← not_lt, ite_not]

private theorem variance_limit_partial (hE : RankWeak.UnitRows μ E)
    (hn : 0 < n) (start : ℕ) :
    Tendsto (fun l => variance (portion E n start l) μ)
      atTop (𝓝 (Series.total n start 2)) := by
  have hi : iIndepFun (PrefixVariance.term E n) μ :=
    (Conditioning.row_independent hE.scaled (t n)).comp
      (fun (j m : ℕ) => ((j:ℝ)+1) * (m:ℝ)) (fun _ => measurable_of_countable _)
  have hs := (Series.summable_term hn start (r := 2) (Or.inl rfl)).prod
  refine hs.hasSum.tendsto_sum_nat.congr (fun l => ?_)
  unfold portion
  rw [IndepFun.variance_sum (fun j _ => term_L2 hE hn j)
    (fun _ _ _ _ h => hi.indepFun h), cut_range]
  refine Eq.trans (Finset.sum_filter_of_ne (p := fun j => start ≤ j)
    (s := Finset.range l) (f := fun j => ∑' k, Series.term n start 2 j k) ?_).symm ?_
  · intro j _ hj
    by_contra h
    exact hj (by simp [Series.term, lt_of_not_ge h])
  · exact Finset.sum_congr rfl fun j hj =>
      (row_variance hE hn (Finset.mem_filter.mp hj).2).symm

private theorem prefix_tendsto (hE : RankWeak.UnitRows μ E)
    (hn : 0 < n) (start : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto (fun l => portion E n start l ω) atTop (𝓝 (weight E n start ω)) := by
  filter_upwards [Conditioning.finite_rows hE.scaled (t_pos hn)] with ω hω
  obtain ⟨m,hm⟩ := hω.bddAbove
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop m] with l hl
  simp only [weight, portion, Finset.sum_apply, PrefixVariance.term, Nat.cast_succ]
  rw [tsum_eq_sum (s := Finset.Ico start l)]
  · exact Finset.sum_congr rfl fun j hj => if_neg (not_lt.mpr (Finset.mem_Ico.mp hj).1)
  · intro j hj
    by_cases h : j < start
    · simp [h]
    have he : rows E n j ω = 0 := by
      by_contra hne
      exact hj (Finset.mem_Ico.mpr ⟨le_of_not_gt h, (hm hne).trans_lt hl⟩)
    simp [he]

omit [IsProbabilityMeasure μ] in
private theorem monotone_moment {F : ℕ → Ω → ℝ} {X : Ω → ℝ} {b : ℝ}
    (hi : ∀ l, Integrable (F l) μ) (hn : ∀ l ω, 0 ≤ F l ω)
    (hm : ∀ ω, Monotone fun l => F l ω)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun l => F l ω) atTop (𝓝 (X ω)))
    (hb : Tendsto (fun l => ∫ ω, F l ω ∂μ) atTop (𝓝 b)) :
    Integrable X μ ∧ (∫ ω, X ω ∂μ) = b := by
  have hp : 0 ≤ᶠ[ae μ] X :=
    ht.mono fun ω hω => ge_of_tendsto hω (Eventually.of_forall fun l => hn l ω)
  have hl : Tendsto (fun l => ∫⁻ ω, ENNReal.ofReal (F l ω) ∂μ) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (X ω) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun l => (hi l).aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun ω _ _ hj => ENNReal.ofReal_le_ofReal (hm ω hj)) ?_
    exact ht.mono fun ω hω => (ENNReal.continuous_ofReal.tendsto _).comp hω
  have hb' : Tendsto (fun l => ∫⁻ ω, ENNReal.ofReal (F l ω) ∂μ)
      atTop (𝓝 (ENNReal.ofReal b)) := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp hb).congr (fun l => ?_)
    exact ofReal_integral_eq_lintegral_ofReal (hi l) (Eventually.of_forall (hn l))
  have hX : Integrable X μ := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
      (fun l => (hi l).aestronglyMeasurable) ht, (hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩
    rw [tendsto_nhds_unique hl hb']
    exact ENNReal.ofReal_lt_top
  exact ⟨hX, tendsto_nhds_unique
    (integral_tendsto_of_tendsto_of_monotone hi hX (Eventually.of_forall hm) ht) hb⟩

/-- Arbitrary deterministic cutoffs, including the full sum and the sum after J.
The squared integrability of the infinite sum is proved along with its variance. -/
theorem variance_eq_total (hE : RankWeak.UnitRows μ E) (hn : 0 < n) (start : ℕ) :
    MemLp (weight E n start) 2 μ ∧
      variance (weight E n start) μ = Series.total n start 2 := by
  let F := portion E n start
  have h2 : ∀ l, MemLp (F l) 2 μ := fun l =>
    memLp_finset_sum' _ (fun j _ => term_L2 hE hn j)
  have hnon : ∀ l ω, 0 ≤ F l ω := by
    intro l ω
    simp only [F, portion, Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => by unfold PrefixVariance.term; positivity
  have hmono : ∀ ω, Monotone (fun l => F l ω) := by
    intro ω a b hab
    simp only [F, portion, Finset.sum_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hab)
      (fun _ _ _ => by unfold PrefixVariance.term; positivity)
  have hm := mean_limit hE hn start
  have ht := prefix_tendsto hE hn start
  obtain ⟨hL,hm'⟩ := monotone_moment (fun l => (h2 l).integrable one_le_two)
    hnon hmono ht hm
  have hs : Tendsto (fun l => ∫ ω, (F l ω)^2 ∂μ) atTop
      (𝓝 (Series.total n start 2 + (truncatedMean n start)^2)) := by
    refine ((variance_limit_partial hE hn start).add (hm.pow 2)).congr (fun l => ?_)
    change variance (F l) μ + (∫ ω, F l ω ∂μ)^2 = _
    rw [variance_def' (h2 l), sub_add_cancel]
    rfl
  obtain ⟨hi,he⟩ := monotone_moment (fun l => (h2 l).integrable_sq)
    (fun l ω => sq_nonneg _) (fun ω i j hij => pow_le_pow_left₀ (hnon i ω) (hmono ω hij) 2)
    (ht.mono (fun ω hω => hω.pow 2)) hs
  have hw := (memLp_two_iff_integrable_sq hL.aestronglyMeasurable).mpr hi
  refine ⟨hw, ?_⟩
  rw [variance_def' hw, hm']
  simp only [Pi.pow_apply]
  rw [he, add_sub_cancel_right]

/-- Equation (2)'s variance asymptotic holds for either prescribed cutoff. -/
theorem variance_limit (hE : RankWeak.UnitRows μ E)
    {start : ℕ → ℕ} (hs : ∀ n, start n = 0 ∨ start n = RankTransfer.J n) :
    Tendsto (fun n => scale n ^ 2 * variance (weight E n (start n)) μ)
      atTop (𝓝 V) := by
  refine (Series.variance_limit hs).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [(variance_eq_total hE hn (start n)).2]

end Window.WeightVariance
