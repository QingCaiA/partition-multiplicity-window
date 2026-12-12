import Window.ExponentialMoments
import Mathlib.Probability.Variance

/-! The alternative argument in §4 for divergence at exponent one.
Group the centered series between consecutive cubes. The expected absolute
block sums are summable. Positivity and a deterministic harmonic bound
fill the gaps between the cube endpoints. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace Window.RankSeries
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

def interval (n : ℕ) := Finset.Ico (n^3) ((n+1)^3)
def block (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ j ∈ interval n, (X j ω - 1/((j:ℝ)+1))

theorem length_bound (n : ℕ) (hn : 0 < n) :
    ((interval n).card:ℝ) ≤ 7 * (n:ℝ)^2 := by
  have h : n^3 ≤ (n+1)^3 := Nat.pow_le_pow_left (Nat.le_succ n) _
  rw [interval,Nat.card_Ico,Nat.cast_sub h]
  push_cast
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem small_harmonic (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ interval n, 1/((j:ℝ)+1)) ≤ 7/(n:ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ∑ _j ∈ interval n, 1/(n:ℝ)^3 := by
      refine Finset.sum_le_sum fun j hj => ?_
      have h : (n:ℝ)^3 ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (length_bound n hn) (by positivity : 0 ≤ 1/(n:ℝ)^3)).trans_eq ?_
      field_simp; ring

variable (h : Extremes.ScaledExponentials μ X)
include h
theorem moments (j : ℕ) :
    MemLp (X j) 2 μ ∧ (∫ ω, X j ω ∂μ) = 1 / ((j:ℝ)+1) ∧
    (∫ ω, (X j ω)^2 ∂μ) = 2 / ((j:ℝ)+1)^2 := by
  have h1 := Extremes.row_moment h (by norm_num : (0:ℝ) < 1) j
  have h2 := Extremes.row_moment h (by norm_num : (0:ℝ) < 2) j
  have hnorm : (fun ω => ‖X j ω‖) =ᵐ[μ] X j :=
    (Extremes.positive_ae h).mono fun _ hw => Real.norm_of_nonneg (hw j).le
  have hg1 : Real.Gamma (1+1) = 1 := by rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one,mul_one]
  have hg : Real.Gamma (2+1) = 2 := by
    rw [Real.Gamma_add_one (by norm_num : (2:ℝ) ≠ 0),show Real.Gamma 2 = 1 by convert hg1 using 2; norm_num,mul_one]
  simp only [Real.rpow_one,hg1, one_mul] at h1
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs,hg,mul_one_div] at h2
  have hi : Integrable (fun ω => (X j ω)^2) μ :=
    Integrable.of_integral_ne_zero (by rw [h2]; positivity)
  refine ⟨(memLp_two_iff_integrable_sq (h.meas j).aestronglyMeasurable).mpr hi,
    (integral_congr_ae hnorm.symm).trans ?_,h2⟩
  simpa using h1

theorem block_moment (n : ℕ) :
    Integrable (block X n) μ ∧
    (0 < n → (∫ ω, ‖block X n ω‖ ∂μ) ≤ 4 * (1/(n:ℝ)^2)) := by
  let S := ∑ i ∈ interval n, X i
  have hs : MemLp S 2 μ := memLp_finset_sum' _ fun i _ => (moments h i).1
  have he : block X n = fun ω => S ω - ∫ a, S a ∂μ := by
    funext ω
    unfold S block
    simp only [Finset.sum_apply,Finset.sum_sub_distrib]
    rw [integral_finset_sum _ (fun i _ => (moments h i).1.integrable one_le_two)]
    simp_rw [fun i => (moments h i).2.1]
  have hz : MemLp (block X n) 2 μ := by
    rw [he]; exact hs.sub (memLp_const _)
  refine ⟨hz.integrable one_le_two,fun hn => ?_⟩
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hvar : variance S μ ≤ 14/(n:ℝ)^4 := by
    unfold S
    rw [IndepFun.variance_sum (fun j _ => (moments h j).1)
      (fun _ _ _ _ hij => h.indep.indepFun hij)]
    calc
      _ ≤ ∑ _j ∈ interval n, 2/(n:ℝ)^6 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : (n:ℝ)^3 ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        rw [variance_def' (moments h j).1]
        simp only [Pi.pow_apply,(moments h j).2.2]
        refine (sub_le_self _ (sq_nonneg _)).trans ?_
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        rw [show 6 = 3*2 by rfl,pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (length_bound n hn)
          (by positivity : 0 ≤ 2/(n:ℝ)^6)).trans_eq ?_
        field_simp
        ring
  have hineq := variance_nonneg (fun ω => ‖block X n ω‖) μ
  rw [variance_def' hz.norm] at hineq
  simp only [Pi.pow_apply, Real.norm_eq_abs, sq_abs] at hineq
  have hd : (∫ ω, (block X n ω)^2 ∂μ) = variance S μ := by
    rw [he,variance_eq_integral hs.aestronglyMeasurable.aemeasurable]
  rw [hd] at hineq
  have hle : 14/(n:ℝ)^4 ≤ (4 * (1/(n:ℝ)^2))^2 := by
    rw [mul_pow,div_pow,← pow_mul]
    rw [← mul_div_assoc,one_pow,mul_one]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hi := (sub_nonneg.mp hineq).trans (hvar.trans hle)
  simp only [Real.norm_eq_abs]
  nlinarith [show 0 ≤ 4 * (1/(n:ℝ)^2) by positivity]

theorem ae_blocks : ∀ᵐ ω ∂μ, Summable (fun j => block X j ω) := by
  have hs : Summable (fun j => ∫ ω, ‖block X j ω‖ ∂μ) := by
    refine (summable_nat_add_iff 1).mp ?_
    have hsum := (Extremes.summable_tail (show (1:ℝ) < 2 by norm_num) 0).mul_left 4
    simp only [Nat.add_zero,Real.rpow_two] at hsum
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _ hsum
    intro i
    simpa using (block_moment h (i+1)).2 (Nat.succ_pos _)
  have he (j) : (∫⁻ ω, ‖block X j ω‖ₑ ∂μ) =
      ENNReal.ofReal (∫ ω, ‖block X j ω‖ ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (block_moment h j).1.norm
      (Eventually.of_forall (fun _ => norm_nonneg _))]
    simp only [ofReal_norm_eq_enorm]
  have hfin : (∑' i, ∫⁻ ω, ‖block X i ω‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hs]
    exact ENNReal.ofReal_ne_top
  have hmeas (j) : AEMeasurable (fun ω => ‖block X j ω‖ₑ) μ :=
    (block_moment h j).1.aestronglyMeasurable.enorm
  rw [← lintegral_tsum hmeas] at hfin
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hmeas) hfin] with ω hw
  apply Summable.of_norm
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hw.ne


omit h in
private theorem between (n : ℕ) : ∃ k : ℕ, k^3 ≤ n ∧ n < (k+1)^3 := by
  have he : ∃ i : ℕ, n < i^3 := by
    refine ⟨n+1, ?_⟩
    exact Nat.lt_of_lt_of_le n.lt_succ_self (Nat.le_self_pow (by decide) _)
  let i := Nat.find he
  have hi : n < i^3 := Nat.find_spec he
  have hp : 0 < i := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hi
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine ⟨k, le_of_not_gt (Nat.find_min he (show k < i by omega)), ?_⟩
  rw [hk] at hi
  exact hi

/-- Almost sure convergence of the centered series in ordinary partial-sum
order. The uncentered divergence is also proved separately by Laplace transforms. -/
theorem centered_converges :
    ∀ᵐ ω ∂μ, ∃ a : ℝ, Tendsto
      (fun N : ℕ => ∑ j ∈ Finset.range N, (X j ω - 1/((j:ℝ)+1))) atTop (𝓝 a) := by
  filter_upwards [ae_blocks h, Extremes.positive_ae h] with ω hb hp
  let F (n : ℕ) := ∑ j ∈ Finset.range n, (X j ω - 1/((j:ℝ)+1))
  let a := ∑' i, block X i ω
  have ht : Tendsto (fun n : ℕ => F (n^3)) atTop (𝓝 a) := by
    refine hb.hasSum.tendsto_sum_nat.congr (fun n => ?_)
    have he (j : ℕ) : block X j ω = F ((j+1)^3) - F (j^3) :=
      Finset.sum_Ico_eq_sub _ (Nat.pow_le_pow_left (Nat.le_succ j) _)
    simp_rw [he]
    rw [Finset.sum_range_sub (fun j => F (j^3))]
    simp [F]
  have h7 : Tendsto (fun i : ℕ => 7/(i:ℝ)) atTop (𝓝 0) := tendsto_natCast_atTop_atTop.const_div_atTop _
  refine ⟨a,Metric.tendsto_nhds.mpr ?_⟩
  intro δ hδ
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (((Metric.tendsto_nhds.mp ht (δ/2) (half_pos hδ)).and
      (h7.eventually (gt_mem_nhds (half_pos hδ)))).and (eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop (K^3)] with n hn
  obtain ⟨k,hk,hk'⟩ := between n
  have hkk : K ≤ k := by
    by_contra! h'
    exact (not_le.mpr hk') ((Nat.pow_le_pow_left h' _).trans hn)
  obtain ⟨⟨hleft,hsmall⟩,hpos⟩ := hK k hkk
  have hright := (hK (k+1) (by omega)).1.1
  rw [Real.dist_eq] at hleft hright
  have haux {i j : ℕ} (h₀ : k^3 ≤ i) (h₁ : i ≤ j) (h₂ : j ≤ (k+1)^3) :
      -(7/(k:ℝ)) ≤ F j - F i := by
    unfold F
    rw [← Finset.sum_Ico_eq_sub _ h₁, Finset.sum_sub_distrib]
    have hu := (Finset.sum_le_sum_of_subset_of_nonneg
      (show Finset.Ico i j ⊆ interval k from Finset.Ico_subset_Ico h₀ h₂)
      (fun m _ _ => by positivity : ∀ m ∈ interval k, m ∉ Finset.Ico i j → 0 ≤ 1/((m:ℝ)+1))).trans
        (small_harmonic k hpos)
    have hl : 0 ≤ ∑ m ∈ Finset.Ico i j, X m ω := Finset.sum_nonneg fun m _ => (hp m).le
    linarith
  change dist (F n) a < δ
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith [(abs_lt.mp hleft).1,haux le_rfl hk hk'.le]
  · linarith [(abs_lt.mp hright).2,haux hk hk'.le le_rfl]

end Window.RankSeries
