import Window.Deletion
import Window.Occupancy
import Window.UnitModel

/-!
An elementary summation of the two costs in the centered comparison.
For late rows we bound m by m²/K above K and use the second moment
of the dominating (unrounded) exponential. This avoids an improper
integral estimate and gives a uniform constant.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace Window.Deletion
open Window.Localization
variable {t : ℝ} {K J j m : ℕ}

private def gap (j : ℕ) := 1/(j:ℝ) - 1/(j+1:ℝ)

private theorem gap_eq {j : ℕ} (hj : 0 < j) :
    gap j = 1/((j:ℝ)*(j+1:ℝ)) := by
  have hp : (0:ℝ) < j := by positivity
  unfold gap
  field_simp

private theorem sum_gap (hk : 0 < K) (s : Finset ℕ) (hs : ∀ j ∈ s, K ≤ j) :
    (∑ j ∈ s, gap j) ≤ 1 / (K:ℝ) := by
  obtain ⟨b,hb⟩ := s.finite_toSet.bddAbove
  let B := b+K+1
  have hkb : K ≤ B := by unfold B; omega
  have hsub : s ⊆ Finset.Ico K B := by
    intro j hj
    have hu : j ≤ b := hb hj
    exact Finset.mem_Ico.mpr ⟨hs j hj,by unfold B; omega⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans ?_
  · intro j hj _
    rw [gap_eq (hk.trans_le (Finset.mem_Ico.mp hj).1)]
    positivity
  · have he := Finset.sum_Ico_sub (fun i : ℕ => -(1 / (i:ℝ))) hkb
    simp only [Nat.cast_succ, neg_sub_neg] at he
    unfold gap
    rw [he]
    exact sub_le_self _ (by positivity)

theorem cost_nonneg (ht : 0 < t) (K J m : ℕ) : 0 ≤ cost t K J m := by
  have hnon (s : Finset ℕ) : 0 ≤ ∑ j ∈ s, mass t j m :=
    Finset.sum_nonneg fun j _ => mass_nonneg ht j m
  exact add_nonneg (mul_nonneg (hnon _) (le_min zero_le_one (hnon _)))
    (le_min zero_le_one (hnon _))

private theorem low_cost (ht : 0 < t) (hk : 0 < K) (hu : t * (K:ℝ)^2 ≤ 1)
    (J : ℕ) (s : Finset ℕ) (hs : ∀ m ∈ s, m ≤ K) :
    (∑ m ∈ s, (m:ℝ) * cost t K J m) ≤ 4 / t := by
  have hb (m : ℕ) : cost t K J m ≤ 2 := by
    have h1 := (prefix_intensity_le ht K m).trans hu
    have h2 : (∑ j ∈ Finset.range K, mass t j m) *
        min 1 (∑ j ∈ Finset.range J, mass t j m) ≤ 1 :=
      (mul_le_of_le_one_right (Finset.sum_nonneg fun i _ => mass_nonneg ht i m)
        (min_le_left _ _)).trans h1
    unfold cost
    exact (add_le_add h2 (min_le_left _ _)).trans_eq (by norm_num)
  have hc : s.card ≤ K+1 := by
    rw [← Finset.card_range (K+1)]
    exact Finset.card_le_card fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (hs m hm))
  have hp : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K from hk)
  calc
    _ ≤ ∑ _i ∈ s, (K:ℝ) * 2 := Finset.sum_le_sum fun m hm =>
      mul_le_mul (Nat.cast_le.mpr (hs m hm)) (hb m) (cost_nonneg ht _ _ _) (by positivity)
    _ ≤ ((K:ℝ)+1) * ((K:ℝ)*2) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ 4 * (K:ℝ)^2 := by nlinarith
    _ ≤ 4/t := (le_div_iff₀ ht).mpr (by linarith)

private theorem high_early (ht : 0 < t) (hk : 0 < K) (J : ℕ) (s : Finset ℕ)
    (hs : ∀ m ∈ s, K < m) :
    (∑ m ∈ s, (m:ℝ) * ((∑ j ∈ Finset.range K, mass t j m) *
      min 1 (∑ j ∈ Finset.range J, mass t j m))) ≤ 1/(t^2*(K:ℝ)^2) := by
  have hkp : (0:ℝ) < K := by positivity
  calc
    _ ≤ ∑ m ∈ s, (1/(t^2*K))*gap m := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hkm := hs m hm
      have hp := hk.trans hkm
      have hb (a : ℕ) : ∑ j ∈ Finset.range a, mass t j m ≤ 1/(t*m*(m+1:ℝ)) :=
        ((intensity ht hp).summable.sum_le_tsum _ (fun i _ => mass_nonneg ht i m)).trans
          (intensity_le ht hp)
      have hnon : 0 ≤ min 1 (∑ j ∈ Finset.range J, mass t j m) :=
        le_min zero_le_one (Finset.sum_nonneg fun i _ => mass_nonneg ht _ _)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (hb K)
        ((min_le_right _ _).trans (hb J)) hnon (by positivity)) (Nat.cast_nonneg m)).trans ?_
      rw [gap_eq hp]
      have hk' : (K:ℝ) ≤ m := Nat.cast_le.mpr hkm.le
      calc
        _ = 1/(t^2*(m+1:ℝ)) * (1/((m:ℝ)*(m+1:ℝ))) := by
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t))) (by positivity)
    _ ≤ 1/(t^2*K) * (1/(K:ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_gap hk s (fun m hm => (hs m hm).le)) (by positivity)
    _ = _ := by ring

/-- The floor coupling bounds the second moment of every geometric row. -/
theorem second_moment (ht : 0 < t) (j : ℕ) (s : Finset ℕ) :
    (∑ m ∈ s, (m:ℝ)^2 * mass t j m) ≤ 2 / (t^2 * (j+1:ℝ)^2) := by
  let X := fun i ω => RankTransfer.row UnitModel.E ω i
  let Q := UnitModel.μ
  let M := Conditioning.row t X
  have hex : Extremes.ScaledExponentials Q X := UnitModel.unit_rows.scaled
  have h : GeometricRows Q M t := rows_of_exponentials hex ht
  have hx : (∫ ω, ‖X j ω‖ ^ 2 ∂Q) = 2 * (1 / (j+1:ℝ)^2) := by
    have he := Extremes.row_moment hex (show (0:ℝ) < 2 by norm_num) j
    rw [Real.Gamma_add_one (show (2:ℝ) ≠ 0 by norm_num)] at he
    have h2 : Real.Gamma 2 = 1 := by simp
    simpa only [h2, Real.rpow_two, mul_one] using he
  have hxi : Integrable (fun ω => ‖X j ω‖ ^ 2) Q :=
    Integrable.of_integral_ne_zero (by rw [hx]; positivity)
  have hterm (m : ℕ) : Integrable (fun ω => (m:ℝ)^2 * hit M j m ω) Q :=
    ((past_hit M (Nat.lt_succ_self j) m).int h).const_mul _
  let Y := fun ω => ∑ m ∈ s, (m:ℝ)^2 * hit M j m ω
  have hi : Integrable Y Q := integrable_finset_sum s (fun m _ => hterm m)
  have hY : (∫ ω, Y ω ∂Q) = ∑ m ∈ s, (m:ℝ)^2 * mass t j m := by
    unfold Y
    rw [integral_finset_sum s (fun m _ => hterm m)]
    simp_rw [integral_const_mul,hit_mean h]
  rw [← hY]
  refine (integral_mono_ae hi (hxi.const_mul (1/t^2)) ?_).trans_eq ?_
  · filter_upwards [Extremes.positive_ae hex] with ω hω
    change Y ω ≤ 1/t^2 * ‖X j ω‖^2
    simp only [Y,hit,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
    split
    · have hh := Nat.floor_le (div_nonneg (hω j).le ht.le)
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2).trans_eq ?_
      rw [Real.norm_of_nonneg (hω j).le,div_pow]
      ring
    · positivity
  · rw [integral_const_mul,hx]
    simp only [div_eq_mul_inv,mul_inv]
    ring

private theorem high_late (ht : 0 < t) (hk : 0 < K) (J : ℕ) (s : Finset ℕ)
    (hs : ∀ m ∈ s, K < m) :
    (∑ m ∈ s, (m:ℝ) * min 1 (∑ j ∈ Finset.Ico K J, mass t j m)) ≤
      2/(t^2*(K:ℝ)^2) := by
  have hkp : (0:ℝ) < K := by positivity
  calc
    _ ≤ ∑ m ∈ s, ∑ j ∈ Finset.Ico K J, (1/(K:ℝ))*((m:ℝ)^2 * mass t j m) := by
      refine Finset.sum_le_sum fun m hm => ?_
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg m)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (mass_nonneg ht _ _)
      rw [one_div, le_inv_mul_iff₀ hkp, pow_two]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs m hm).le) (Nat.cast_nonneg _)
    _ ≤ ∑ j ∈ Finset.Ico K J, (2/(t^2*K)) * gap j := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj0 := hk.trans_le (Finset.mem_Ico.mp hj).1
      rw [← Finset.mul_sum, gap_eq hj0]
      refine (mul_le_mul_of_nonneg_left (second_moment ht j s) (by positivity : 0 ≤ 1/(K:ℝ))).trans ?_
      calc
        _ = (2/(t^2*K)) * (1 / (j+1:ℝ)^2) := by
          simp only [div_eq_mul_inv,mul_inv]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    _ ≤ (2/(t^2*K)) * (1/(K:ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_gap hk _ (fun j hj => (Finset.mem_Ico.mp hj).1))
        (by positivity)
    _ = _ := by ring

/-- Both parts of the row-variance estimate summed over arbitrary finite
    bins. This includes the cutoff at m=n used for the complex powers. -/
theorem cost_sum (ht : 0 < t) (hk : 0 < K)
    (hu : t * (K:ℝ)^2 ≤ 1) (hl : 1 ≤ 4 * (t * (K:ℝ)^2))
    (J : ℕ) (s : Finset ℕ) :
    (∑ m ∈ s, (m:ℝ) * cost t K J m) ≤ 16/t := by
  let lo := s.filter (fun m => m ≤ K)
  let hi := s.filter (fun m => ¬ m ≤ K)
  have h₁ := low_cost ht hk hu J lo (fun _ hm => (Finset.mem_filter.mp hm).2)
  have hcut : ∀ m ∈ hi, K < m := fun _ hm => not_le.mp (Finset.mem_filter.mp hm).2
  have h₂ : (∑ m ∈ hi, (m:ℝ) * cost t K J m) ≤ 1/(t^2*(K:ℝ)^2) + 2/(t^2*(K:ℝ)^2) := by
    unfold cost
    simp only [mul_add, Finset.sum_add_distrib]
    exact add_le_add (high_early ht hk J hi hcut) (high_late ht hk J hi hcut)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun m => m ≤ K)]
  refine (add_le_add h₁ h₂).trans ?_
  have he : 1/(t^2*(K:ℝ)^2) ≤ 4/t := by
    rw [div_le_div_iff₀ (by positivity) ht]
    linarith [mul_le_mul_of_nonneg_left hl ht.le]
  rw [show 2 / (t^2*(K:ℝ)^2) = 2 * (1/(t^2*(K:ℝ)^2)) by ring]
  linarith [show 16/t = 4*(4/t) by ring]

/-- The paper's floor cutoff obeys the two numerical bounds needed above. -/
theorem row_cutoff (ht : 0 < t) (ht' : t ≤ 1) :
    let K := ⌊1/Real.sqrt t⌋₊
    0 < K ∧ t*(K:ℝ)^2 ≤ 1 ∧ 1 ≤ 4*(t*(K:ℝ)^2) := by
  let K := ⌊1/Real.sqrt t⌋₊
  have hp := Real.sqrt_pos.mpr ht
  have hs : Real.sqrt t ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using ht'⟩)
  have hk : 1 ≤ K := (Nat.le_floor_iff (by positivity : (0:ℝ) ≤ 1/Real.sqrt t)).mpr
    (by rw [Nat.cast_one]; exact (one_le_div hp).mpr hs)
  have hlo : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have hm : (K:ℝ) * Real.sqrt t ≤ 1 :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hu : 1 < ((K:ℝ)+1)*Real.sqrt t :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have hu' : 1 ≤ 2*((K:ℝ)*Real.sqrt t) := by nlinarith
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ (K:ℝ) * Real.sqrt t) hm 2
  have hq' := pow_le_pow_left₀ zero_le_one hu' 2
  rw [mul_pow, Real.sq_sqrt ht.le, one_pow] at hq
  rw [one_pow, mul_pow, mul_pow, Real.sq_sqrt ht.le] at hq'
  exact ⟨hk,by linarith,by linarith⟩

end Window.Deletion
