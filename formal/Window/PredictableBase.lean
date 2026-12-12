import Window.PredictableData

/-!
Finite categorical martingale identities. On revealing row j the variance
is the weighted sum of squared coefficients minus their weighted mean
squared. Orthogonality of the centered row gives the exact isometry.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Classical
namespace Window.Predictable
open Window.Localization Window.Deletion
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M : ℕ → Ω → ℕ} {t : ℝ} {s : Finset ℕ} {A : ℕ → ℕ → Ω → ℝ}
variable {j J : ℕ} {B : ℝ}

omit [MeasurableSpace Ω] in
theorem rowVar_past (hA : ∀ j, ∀ m ∈ s, Past M j (A j m)) (j : ℕ) :
    Past M j (rowVar M t s A j) :=
  (Past.sum (A := fun m ω => A j m ω ^ 2 * mass t j m)
    (fun m hm => (hA j m hm).sq.mul (Past.const _))).sub
    (Past.sum (A := fun m ω => A j m ω * mass t j m)
      (fun m hm => (hA j m hm).mul (Past.const _))).sq

omit [MeasurableSpace Ω] in
theorem total_past (hA : ∀ j, ∀ m ∈ s, Past M j (A j m)) (J : ℕ) :
    Past M J (total M t s A J) :=
  Past.sum (A := rowVar M t s A) (fun i hi =>
    (rowVar_past hA i).mono (Finset.mem_range.mp hi).le)

variable (h : GeometricRows μ M t)
include h

theorem mass_sum_le (j : ℕ) (s : Finset ℕ) : (∑ m ∈ s, mass t j m) ≤ 1 := by
  have he (ω : Ω) : (∑ m ∈ s, hit M j m ω) ≤ 1 := by
    simp only [hit,Finset.sum_ite_eq]
    split <;> simp
  have hi (m : ℕ) := (past_hit M (Nat.lt_succ_self j) m).int h
  have he' := integral_mono (integrable_finset_sum s (fun m _ => hi m)) (integrable_const 1) he
  rw [integral_finset_sum s (fun m _ => hi m)] at he'
  simpa only [hit_mean h, integral_const, measureReal_univ_eq_one, one_smul] using he'

theorem rowVar_nonneg (s : Finset ℕ) (A : ℕ → ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) :
    0 ≤ rowVar M t s A j ω := by
  let z := ∑ m ∈ s, A j m ω * mass t j m
  have hterm (m : ℕ) : 0 ≤ A j m ω ^ 2 * mass t j m -
      2 * z * (A j m ω * mass t j m) + z^2 * mass t j m := by
    nlinarith only [mul_nonneg (sq_nonneg (A j m ω-z)) (mass_nonneg h.pos j m)]
  have ht := Finset.sum_nonneg (s := s) fun m _ => hterm m
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at ht
  change 0 ≤ (∑ m ∈ s, A j m ω ^ 2 * mass t j m) - 2*z*z +
    z^2 * (∑ m ∈ s, mass t j m) at ht
  change 0 ≤ (∑ m ∈ s, A j m ω ^ 2 * mass t j m) - z^2
  nlinarith only [ht, mul_le_mul_of_nonneg_left (mass_sum_le h j s) (sq_nonneg z)]

theorem weighted_abs {b : ℕ → ℝ} (hb : 0 ≤ B) (hw : ∀ m ∈ s, |b m| ≤ B) (j : ℕ) :
    |∑ m ∈ s, b m * mass t j m| ≤ B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_right hb (mass_sum_le h j s))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [abs_mul,abs_of_nonneg (mass_nonneg h.pos _ _)]
  exact mul_le_mul_of_nonneg_right (hw _ hm) (mass_nonneg h.pos _ _)

theorem jump_abs (hb : 0 ≤ B) (hw : ∀ m ∈ s, ∀ ω, |A j m ω| ≤ B) (ω : Ω) :
    |jump M t j s (A j) ω| ≤ 2*B := by
  have hhit : |∑ m ∈ s, A j m ω * hit M j m ω| ≤ B := by
    simp only [hit,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
    split
    · rename_i hm
      exact hw _ hm _
    · simpa using hb
  unfold jump
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add hhit
    (weighted_abs h (b := fun m => A j m ω) hb (fun m hm => hw m hm ω) j))

theorem step_mean (hA : ∀ j, ∀ m ∈ s, Past M j (A j m)) (j : ℕ) :
    (∫ ω, jump M t j s (A j) ω ^ 2 ∂μ) = ∫ ω, rowVar M t s A j ω ∂μ := by
  let Z ω := ∑ m ∈ s, A j m ω * mass t j m
  let D := jump M t j s (A j)
  have hz : Past M j Z := Past.sum (A := fun m ω => A j m ω * mass t j m)
    (fun m hm => (hA j m hm).mul (Past.const _))
  have hD : Past M (j+1) D := jump_past t (hA j)
  have horth : (∫ ω, 2 * Z ω * D ω ∂μ) = 0 :=
    jump_orthogonal h ((Past.const 2).mul hz) (hA j)
  have haux (ω : Ω) : D ω^2 + 2*Z ω*D ω + Z ω^2 =
      ∑ m ∈ s, A j m ω^2 * hit M j m ω := by
    have hd : D ω + Z ω = ∑ m ∈ s, A j m ω * hit M j m ω := by
      simp only [D,jump,Z,mul_sub,Finset.sum_sub_distrib,sub_add_cancel]
    rw [show D ω^2 + 2*Z ω*D ω + Z ω^2 = (D ω + Z ω)^2 by ring,hd]
    simp only [hit,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
    split <;> simp
  have hi : Integrable (fun ω => 2*Z ω * D ω) μ :=
    ((((Past.const 2).mul hz).mono (Nat.le_succ j)).mul hD).int h
  have hi' : Integrable (fun ω => D ω^2 + 2*Z ω*D ω) μ := (hD.sq.int h).add hi
  have hs (m) (hm : m ∈ s) :
      Integrable (fun ω => A j m ω^2 * hit M j m ω) μ :=
    (((hA j m hm).sq.mono (Nat.le_succ j)).mul (past_hit M (Nat.lt_succ_self j) m)).int h
  have hp (m) (hm : m ∈ s) :
      Integrable (fun ω => A j m ω^2 * mass t j m) μ :=
    ((hA j m hm).sq.int h).mul_const _
  have haux' := integral_congr_ae (μ := μ) (Eventually.of_forall haux)
  rw [integral_add hi' (hz.sq.int h), integral_add (hD.sq.int h) hi,
    horth,add_zero, integral_finset_sum s hs] at haux'
  unfold rowVar
  rw [integral_sub (integrable_finset_sum s hp) (hz.sq.int h),integral_finset_sum s hp]
  apply eq_sub_iff_add_eq.mpr
  refine haux'.trans (Finset.sum_congr rfl fun m hm => ?_)
  rw [past_times_hit h (hA j m hm).sq, integral_mul_const]

theorem expected_total (hA : ∀ j, ∀ m ∈ s, Past M j (A j m)) (J : ℕ) :
    (∫ ω, total M t s A J ω ∂μ) = variance (mart M t s A J) μ := by
  have hzero := mart_mean h hA J
  rw [variance_of_integral_eq_zero ((mart_past t hA J).meas h).aemeasurable hzero]
  induction J with
  | zero => simp [total,mart]
  | succ k ih =>
    let X := mart M t s A k
    let Y := jump M t k s (A k)
    have hx : Past M k X := mart_past t hA k
    have hy : Past M (k+1) Y := jump_past t (hA k)
    have he (ω) : mart M t s A (k+1) ω ^ 2 =
        (X ω ^ 2 + 2 * X ω * Y ω) + Y ω ^ 2 := by
      simp only [X,Y,mart,Finset.sum_range_succ]
      ring
    have hi : Integrable (fun ω => 2 * X ω * Y ω) μ :=
      ((((Past.const 2).mul hx).mono (Nat.le_succ k)).mul hy).int h
    have hi' : Integrable (fun ω => X ω ^ 2 + 2 * X ω * Y ω) μ := (hx.sq.int h).add hi
    have ho : (∫ ω, 2 * X ω * Y ω ∂μ) = 0 :=
      jump_orthogonal h ((Past.const 2).mul hx) (hA k)
    have ht (ω) : total M t s A (k+1) ω = total M t s A k ω + rowVar M t s A k ω :=
      Finset.sum_range_succ _ _
    simp_rw [he, ht]
    rw [integral_add hi' (hy.sq.int h), integral_add (hx.sq.int h) hi, ho,add_zero,
      integral_add ((total_past hA k).int h) ((rowVar_past hA k).int h)]
    exact congrArg₂ (· + ·) (ih (mart_mean h hA k)) (step_mean h hA k).symm

theorem suffix_sum (J m : ℕ) :
    (∑ j ∈ Finset.range J, survive t (j+1) J m * mass t j m) ≤ 1 := by
  let f := fun i => survive t i J m
  have he (j) (hj : j ∈ Finset.range J) :
      survive t (j+1) J m * mass t j m = f (j+1) - f j := by
    unfold f
    rw [survive_split t m (Finset.mem_range.mp hj)]
    ring
  rw [Finset.sum_congr rfl he, Finset.sum_range_sub]
  exact (sub_le_self _ (survive_bounds h 0 J m).1).trans (survive_bounds h J J m).2

theorem abs_weight (J j m : ℕ) (w : ℕ → ℝ) (ω : Ω) :
    |weighted M t 0 J w j m ω| ≤ |w m| := by
  have hb := survive_bounds h (j+1) J m
  simp only [weighted,coeff,early,Nat.not_lt_zero,if_false,sub_zero,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_of_nonneg hb.1]
  unfold miss
  split <;> simp [hb.2]

theorem rowVar_upper (_hb : 0 ≤ B) (hw : ∀ m ∈ s, ∀ ω, |A j m ω| ≤ B) (ω : Ω) :
    rowVar M t s A j ω ≤ B^2 := by
  unfold rowVar
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg B) (mass_sum_le h j s))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right ?_ (mass_nonneg h.pos _ _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw m hm ω) 2

theorem total_upper (J : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (ω : Ω) :
    total M t s (weighted M t 0 J w) J ω ≤ ∑ m ∈ s, w m ^ 2 := by
  unfold total rowVar
  simp only [Finset.sum_sub_distrib]
  refine (sub_le_self _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m _ => ?_
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg (w m)) (suffix_sum h J m))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hb := survive_bounds h (j+1) J m
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mass_nonneg h.pos _ _)
  simp only [weighted,mul_pow,coeff,early,Nat.not_lt_zero,if_false,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold miss
  split
  · simp [hb.1]
  · simp only [one_pow,one_mul]
    nlinarith [hb.1,hb.2]

end Window.Predictable
