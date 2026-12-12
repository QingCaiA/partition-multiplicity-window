import Window.Estimates
import Window.Kernel
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Variance

/-!
# Second moments of weighted occupancy

Within one row two different values cannot occur together. Independence
between rows makes the indicators for the presence of these values negatively
correlated. We handle signed weights by comparison with absolute values.
-/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Window.Occupancy

open Window.Model Window.Localization Window.Estimates

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M : ℕ → Ω → ℕ} {u : ℝ}

def hit (M : ℕ → Ω → ℕ) (J m : ℕ) := (missing M J m)ᶜ

omit [MeasurableSpace Ω] in
theorem hit_iff {J m : ℕ} {ω : Ω} :
    ω ∈ hit M J m ↔ ∃ j < J, M j ω = m := by
  simp [hit,missing]

omit [IsProbabilityMeasure μ] in
theorem hit_meas (h : GeometricRows μ M u) (J m : ℕ) : MeasurableSet (hit M J m) :=
  (MeasurableSet.biInter (Finset.countable_toSet _) (fun j _ =>
    ((h.meas j) (measurableSet_singleton m)).compl)).compl

omit [IsProbabilityMeasure μ] in
theorem hit_prob (h : GeometricRows μ M u) (J : ℕ) {m : ℕ} (hm : 0 < m) :
    μ.real (hit M J m) ≤ 1 / (u * m * (m+1 : ℝ)) := by
  have he : hit M J m = ⋃ j ∈ Finset.range J, {ω | M j ω = m} := by
    ext ω
    simp only [hit_iff,mem_iUnion,Finset.mem_range,mem_setOf_eq]
    exact ⟨fun ⟨j,hj,he⟩ => ⟨j,hj,he⟩, fun ⟨j,hj,he⟩ => ⟨j,hj,he⟩⟩
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  simp_rw [h.prob]
  exact ((intensity h.pos hm).summable.sum_le_tsum _ (fun i _ => mass_nonneg h.pos i m)).trans
    (intensity_le h.pos hm)

private theorem neg_compl {A B : Set Ω} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h : μ.real (A ∩ B) ≤ μ.real A * μ.real B) :
    μ.real (Aᶜ ∩ Bᶜ) ≤ μ.real Aᶜ * μ.real Bᶜ := by
  rw [← compl_union,measureReal_compl (ha.union hb),measureReal_compl ha,
    measureReal_compl hb,measureReal_univ_eq_one]
  linarith [measureReal_union_add_inter (μ := μ) (s := A) hb]

theorem log_scale {n : ℕ} (hn : 1 ≤ H n) : Real.log n ≤ 4 * H n := by
  have hp : 0 < n := by
    by_contra! hh
    norm_num [Nat.eq_zero_of_le_zero hh,H,t] at hn
  have ht := t_pos hp
  have h₁ : (n:ℝ) ≤ 2 * (1/t n)^2 := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm,
      SizeLower.scale_identity hp]
    nlinarith [Real.pi_pos,Real.pi_lt_d2]
  have he := Real.log_le_log (show (0 : ℝ) < n by positivity) h₁
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at he
  push_cast at he
  change Real.log n ≤ Real.log 2 + 2 * H n at he
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem power_bound {n : ℕ} (hn : 1 ≤ H n) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
    ‖(m:ℂ) ^ exponent n z‖^2 ≤ Real.exp (8*R) * (m:ℝ) := by
  obtain ⟨hm1,hm2⟩ := Finset.mem_Icc.mp hm
  have hpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm1)
  have h0 := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm1)
  have hle := (Real.log_le_log hpos (Nat.cast_le.mpr hm2)).trans (log_scale hn)
  have hH : 0 < H n := by linarith
  have hR := (norm_nonneg z).trans hz
  have hz' := (le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans hz)
  have he : (exponent n z).re = 1 / 2 + z.re / H n := by simp [exponent]
  rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hpos,he,
    Real.rpow_def_of_pos hpos,sq,← Real.exp_add]
  conv_rhs => rw [← Real.exp_log hpos,← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonneg_left hz' h0
  have hmul' := mul_le_mul_of_nonneg_right hle hR
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem hit_negative (h : GeometricRows μ M u) (J : ℕ) {m l : ℕ} (hne : m ≠ l) :
    μ.real (hit M J m ∩ hit M J l) ≤ μ.real (hit M J m) * μ.real (hit M J l) := by
  have hm (m : ℕ) : MeasurableSet (missing M J m) :=
    by simpa only [hit, compl_compl] using (hit_meas h J m).compl
  apply neg_compl (hm m) (hm l)
  let A := fun j => {ω | M j ω = m}
  let B := fun j => {ω | M j ω = l}
  have hA (j) : MeasurableSet (A j) := h.meas j (measurableSet_singleton m)
  have hB (j) : MeasurableSet (B j) := h.meas j (measurableSet_singleton l)
  have h₁ := h.indep.meas_biInter (S := Finset.range J) (s := fun j => (A j)ᶜ)
    (fun _ _ => MeasurableSet.compl ⟨{m},measurableSet_singleton m,rfl⟩)
  have h₂ := h.indep.meas_biInter (S := Finset.range J) (s := fun j => (B j)ᶜ)
    (fun _ _ => MeasurableSet.compl ⟨{l},measurableSet_singleton l,rfl⟩)
  have h₃ := h.indep.meas_biInter (S := Finset.range J) (s := fun j => (A j)ᶜ ∩ (B j)ᶜ)
    (fun _ _ => MeasurableSet.inter
      (MeasurableSet.compl ⟨{m},measurableSet_singleton m,rfl⟩)
      (MeasurableSet.compl ⟨{l},measurableSet_singleton l,rfl⟩))
  have he : missing M J m ∩ missing M J l =
      ⋂ j ∈ Finset.range J, (A j)ᶜ ∩ (B j)ᶜ := by
    simp only [iInter_inter_distrib]
    rfl
  change μ (missing M J m) = _ at h₁
  change μ (missing M J l) = _ at h₂
  simp only [measureReal_def,he,h₃,h₁,h₂,ENNReal.toReal_prod,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg) ?_
  intro j _
  apply neg_compl (hA j) (hB j)
  have hz : A j ∩ B j = ∅ := by
    ext ω
    exact iff_false_intro (fun hw => hne (Eq.trans (Eq.symm hw.1) hw.2))
  rw [hz, measureReal_empty]
  exact mul_nonneg measureReal_nonneg measureReal_nonneg

def weighted (M : ℕ → Ω → ℕ) (J : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (ω : Ω) :=
  ∑ m ∈ s, (hit M J m).indicator (fun _ => w m) ω

theorem weighted_L2 (h : GeometricRows μ M u) (J : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    MemLp (weighted M J s w) 2 μ :=
  memLp_finset_sum _ (fun m _ => (memLp_const (w m)).indicator (hit_meas h J m))

def cov (μ : Measure Ω) (M : ℕ → Ω → ℕ) (J m l : ℕ) :=
  μ.real (hit M J m ∩ hit M J l) - μ.real (hit M J m) * μ.real (hit M J l)

theorem weighted_variance (h : GeometricRows μ M u) (J : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    variance (weighted M J s w) μ =
      ∑ m ∈ s, ∑ l ∈ s, w m * w l * cov μ M J m l := by
  let Z (m : ℕ) := (hit M J m).indicator (fun _ => w m)
  have hm (m : ℕ) : Integrable (Z m) μ := (integrable_const _).indicator (hit_meas h J m)
  have hprod (m l : ℕ) : (fun ω => Z m ω * Z l ω) =
      (hit M J m ∩ hit M J l).indicator (fun _ => w m * w l) := by
    funext ω
    by_cases a : ω ∈ hit M J m <;> by_cases b : ω ∈ hit M J l <;>
      simp [Z,Set.indicator,a,b]
  have hi (m l : ℕ) : Integrable (fun ω => Z m ω * Z l ω) μ := by
    rw [hprod]
    exact (integrable_const _).indicator ((hit_meas h J m).inter (hit_meas h J l))
  rw [variance_def' (weighted_L2 h J s w)]
  change (∫ ω, (∑ m ∈ s, Z m ω)^2 ∂μ) -
    (∫ ω, ∑ m ∈ s, Z m ω ∂μ)^2 = _
  simp only [sq, Finset.sum_mul_sum]
  rw [integral_finset_sum _ (fun m _ => integrable_finset_sum _ (fun l _ => hi m l)),
    integral_finset_sum _ (fun m _ => hm m),Finset.sum_mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [integral_finset_sum _ (fun l _ => hi m l),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [hprod,integral_indicator_const _ ((hit_meas h J m).inter (hit_meas h J l))]
  unfold Z
  rw [integral_indicator_const _ (hit_meas h J m),integral_indicator_const _ (hit_meas h J l)]
  simp only [smul_eq_mul,cov]
  ring

/-- The sum of the covariance terms for w and |w| is nonpositive off the diagonal. -/
theorem weighted_bound (h : GeometricRows μ M u) (J : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    variance (weighted M J s w) μ ≤ 2 * ∑ m ∈ s, w m ^ 2 * μ.real (hit M J m) := by
  have hpos := variance_nonneg (weighted M J s (fun m => |w m|)) μ
  refine (le_add_of_nonneg_right hpos).trans ?_
  rw [weighted_variance h,weighted_variance h,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ l ∈ s, if m = l then 2 * (w m ^ 2 * μ.real (hit M J m)) else 0 := by
      apply Finset.sum_le_sum
      intro l _
      rw [← add_mul,← abs_mul]
      split
      · rename_i he
        subst l
        rw [← sq,abs_of_nonneg (sq_nonneg _),cov,inter_self]
        nlinarith [mul_nonneg (sq_nonneg (w m)) (sq_nonneg (μ.real (hit M J m)))]
      · rename_i he
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [neg_le_abs (w m * w l)])
          (sub_nonpos.mpr (hit_negative h J he))
    _ = _ := by simp [hm]

def weightedC (M : ℕ → Ω → ℕ) (J : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) (ω : Ω) :=
  ∑ m ∈ s, (hit M J m).indicator (fun _ => w m) ω

theorem weightedC_L2 (h : GeometricRows μ M u) (J : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) :
    MemLp (weightedC M J s w) 2 μ :=
  memLp_finset_sum _ (fun m _ => (memLp_const (w m)).indicator (hit_meas h J m))

omit [MeasurableSpace Ω] in
theorem weightedC_re (J : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) (ω : Ω) :
    (weightedC M J s w ω).re = weighted M J s (fun m => (w m).re) ω := by
  rw [weightedC, Complex.re_sum, weighted]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : ω ∈ hit M J m <;> simp [h,Set.indicator]

omit [MeasurableSpace Ω] in
theorem weightedC_im (J : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) (ω : Ω) :
    (weightedC M J s w ω).im = weighted M J s (fun m => (w m).im) ω := by
  rw [weightedC, Complex.im_sum, weighted]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : ω ∈ hit M J m <;> simp [h,Set.indicator]

private theorem complex_sq (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]

theorem weightedC_bound (h : GeometricRows μ M u) (J : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) :
    (∫ ω, ‖weightedC M J s w ω - ∫ ξ, weightedC M J s w ξ ∂μ‖^2 ∂μ)
      ≤ 2 * ∑ m ∈ s, ‖w m‖ ^ 2 * μ.real (hit M J m) := by
  let X := weightedC M J s w
  let a := fun m => (w m).re
  let b := fun m => (w m).im
  have ha := weighted_L2 h J s a
  have hb := weighted_L2 h J s b
  have hi : Integrable X μ := (weightedC_L2 h J s w).integrable one_le_two
  have hr : (∫ ω, X ω ∂μ).re = ∫ ω, weighted M J s a ω ∂μ := by
    simpa only [RCLike.re_eq_complex_re,X,weightedC_re,a] using (integral_re hi).symm
  have ht : (∫ ω, X ω ∂μ).im = ∫ ω, weighted M J s b ω ∂μ := by
    simpa only [RCLike.im_eq_complex_im,X,weightedC_im,b] using (integral_im hi).symm
  have he : ∀ ω, ‖X ω - ∫ ξ, X ξ ∂μ‖^2 =
      (weighted M J s a ω - ∫ ξ, weighted M J s a ξ ∂μ)^2 +
      (weighted M J s b ω - ∫ ξ, weighted M J s b ξ ∂μ)^2 := by
    intro ω
    rw [complex_sq,Complex.sub_re,Complex.sub_im,hr,ht]
    simp only [X,weightedC_re,weightedC_im,a,b]
  change (∫ ω, ‖X ω - ∫ ξ, X ξ ∂μ‖^2 ∂μ) ≤ _
  simp_rw [he]
  rw [integral_add (f := fun ω => (weighted M J s a ω - ∫ ξ, weighted M J s a ξ ∂μ)^2)
    (g := fun ω => (weighted M J s b ω - ∫ ξ, weighted M J s b ξ ∂μ)^2)
    (ha.sub (memLp_const _)).integrable_sq (hb.sub (memLp_const _)).integrable_sq,
    ← variance_eq_integral ha.aestronglyMeasurable.aemeasurable,
    ← variance_eq_integral hb.aestronglyMeasurable.aemeasurable]
  refine (add_le_add (weighted_bound h J s a) (weighted_bound h J s b)).trans ?_
  simp only [complex_sq,add_mul,Finset.sum_add_distrib,mul_add,a,b]
  exact le_rfl

omit [IsProbabilityMeasure μ] in
private theorem sum_weight_bound {n : ℕ} (h : GeometricRows μ M (t n))
    (hn : 1 ≤ H n) (J : ℕ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    (∑ m ∈ Finset.Icc 1 n, ‖(m:ℂ)^exponent n z‖^2 * μ.real (hit M J m))
      ≤ (Real.exp (8*R) / t n) * (5 * H n) := by
  have ht := h.pos
  have hu : (∑ m ∈ Finset.Icc 1 n, (m:ℝ)⁻¹) ≤ 5 * H n := by
    have he := harmonic_le_one_add_log n
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at he
    linarith [log_scale hn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ Real.exp (8*R) / t n))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have hm0 : 0 < m := (Finset.mem_Icc.mp hm).1
  refine (mul_le_mul (power_bound hn hz hm) (hit_prob h J hm0)
    measureReal_nonneg (by positivity)).trans ?_
  have hm' : (0:ℝ) < m := by positivity
  calc
    _ = (Real.exp (8*R) / t n) * (m+1:ℝ)⁻¹ := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le hm' (by linarith)

section Prefix
variable {S : Type} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
variable {E : ℕ → S → ℝ}

omit [MeasurableSpace S] in
theorem distinctSum_eq (E : ℕ → S → ℝ) (n : ℕ) (z : ℂ) :
    distinctSum n E z = weightedC (Local.rows E n) (RankTransfer.J n)
      (Finset.Icc 1 n) (fun m => (m:ℂ) ^ exponent n z) := by
  funext ω
  have he : (bins n E ω).filter (fun m => m ≤ n) =
      (Finset.Icc 1 n).filter (fun m => ω ∈ hit (Local.rows E n) (RankTransfer.J n) m) := by
    ext m
    simp only [bins,Finset.mem_filter,Finset.mem_Icc, Finset.mem_erase,Finset.mem_image,
      Finset.mem_range,hit_iff,Nat.one_le_iff_ne_zero]
    tauto
  rw [distinctSum,← Finset.sum_filter, he,Finset.sum_filter]
  simp only [weightedC, Set.indicator_apply]

theorem distinctSum_L2 (hE : RankWeak.UnitRows ν E) {n : ℕ} (hn : 0 < n) (z : ℂ) :
    MemLp (distinctSum n E z) 2 ν := by
  rw [distinctSum_eq]
  exact weightedC_L2 (rows_of_exponentials hE.scaled (t_pos hn)) _ _ _

theorem prefix_bound (hE : RankWeak.UnitRows ν E) {n : ℕ} (hn : 0 < n) (hh : 1 ≤ H n)
    {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    Integrable (distinctSum n E z) ν ∧
    Integrable (fun ω => ‖F ν E n ω z‖^2) ν ∧
    (∫ ω, ‖F ν E n ω z‖^2 ∂ν) ≤ 10 * Real.exp (8*R) := by
  have ht := t_pos hn
  have hH : 0 < H n := by linarith
  have hgeom : GeometricRows ν (Local.rows E n) (t n) :=
    rows_of_exponentials hE.scaled ht
  have hL := distinctSum_L2 hE hn z
  have hs := hL.sub (memLp_const (∫ ω, distinctSum n E z ω ∂ν))
  have hi : MemLp (fun ω => F ν E n ω z) 2 ν :=
    hs.const_mul (Real.sqrt (t n / H n) : ℂ)
  refine ⟨hL.integrable one_le_two,
    (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi, ?_⟩
  have hw := weightedC_bound hgeom (RankTransfer.J n) (Finset.Icc 1 n)
    (fun m => (m:ℂ)^exponent n z)
  rw [← distinctSum_eq] at hw
  simp only [F,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (div_nonneg ht.le hH.le),integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (hw.trans (mul_le_mul_of_nonneg_left (sum_weight_bound hgeom hh (RankTransfer.J n) hz)
      (by norm_num))) (div_nonneg ht.le hH.le)).trans ?_
  exact le_of_eq (by field_simp; ring)

/-- The geometric distinct sum has a bounded centered second moment at every
point of a fixed disk, uniformly in the partition size once H ≥ 1. -/
theorem boltzmann_bound (hE : RankWeak.UnitRows ν E) {R : ℝ} (_hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
      Integrable (distinctSum n E z) ν ∧ Integrable (fun ω => ‖F ν E n ω z‖^2) ν ∧
        (∫ ω, ‖F ν E n ω z‖^2 ∂ν) ≤ C := by
  refine ⟨10 * Real.exp (8*R),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),Kernel.tendsto_H.eventually
    (eventually_ge_atTop (1:ℝ))] with n hn h
  exact fun _ hz => prefix_bound hE hn h hz

end Prefix

end Window.Occupancy
