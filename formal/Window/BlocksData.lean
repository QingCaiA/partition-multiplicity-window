import Window.Approx
import Window.Samples

/-! Cutoffs and harmonic mass of the rows discarded in §6. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Classical
namespace Window.Blocks
open Window.Model Window.UnitModel Window.Deletion Window.Fourier

def k (n : ℕ) := ⌊(K n : ℝ) / H n⌋₊
def d (n : ℕ) := min (k n) ⌊Real.sqrt (H n)⌋₊
def middle (n : ℕ) := Finset.Ico (d n) (k n)
def outer (n : ℕ) := Finset.range (K n) \ middle n

variable {n : ℕ}

theorem d_le (n : ℕ) : d n ≤ k n := min_le_left _ _

theorem k_le (hh : 1 ≤ H n) : k n ≤ K n :=
  Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg _) hh)

theorem k_le_J (hn : 0 < n) (hh : 1 ≤ H n) : k n ≤ RankTransfer.J n :=
  (k_le hh).trans (cutoff_le hn hh)

theorem k_small : Tendsto (fun n => eps n * (k n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (Kernel.tendsto_H.const_div_atTop 1)
  · filter_upwards with n
    unfold eps
    positivity
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp := H_pos hn
  have he : 0 < eps n := Real.sqrt_pos.mpr (t_pos (by omega : 0 < n))
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le
    (by positivity : 0 ≤ (K n:ℝ)/H n)) he.le).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((le_div_iff₀' he).mp (Nat.floor_le (by positivity))) hp.le

theorem k_grows : Tendsto k atTop atTop := by
  have hz : Tendsto (fun n => H n * eps n) atTop (𝓝 0) := by
    have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) (1/2)
      (by norm_num)).comp Kernel.tendsto_H
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have ht := t_pos hn
    change H n ^ (1:ℝ) * Real.exp (-(1/2)*H n) = _
    rw [Real.rpow_one,H,one_div,Real.log_inv,show -(1/2)* -Real.log (t n) =
      Real.log (t n)/2 by ring,Real.exp_half,Real.exp_log ht]
    rfl
  have he : Tendsto eps atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using RankTransfer.mesh_zero.sqrt
  apply tendsto_nat_floor_atTop.comp
  apply tendsto_atTop.2
  intro b
  have hl : Tendsto (fun n => b * (H n * eps n) + eps n) atTop (𝓝 0) := by
    simpa using (hz.const_mul b).add he
  filter_upwards [eventually_ge_atTop 2, hl.eventually_lt_const zero_lt_one] with n hn hh
  have hH := H_pos hn
  have hp : 0 < eps n := Real.sqrt_pos.mpr (t_pos (by omega : 0 < n))
  have h1 : 1 < ((K n : ℝ)+1) * eps n :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  rw [le_div_iff₀ hH]
  exact le_of_mul_le_mul_right (by linarith) hp

theorem d_grows : Tendsto d atTop atTop := by
  have hs : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact tendsto_rpow_atTop (by norm_num)
  have hg : Tendsto (fun n => ⌊Real.sqrt (H n)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hs.comp Kernel.tendsto_H)
  apply tendsto_atTop.2
  intro b
  filter_upwards [k_grows.eventually (eventually_ge_atTop b),
    hg.eventually (eventually_ge_atTop b)] with n h₁ h₂
  exact le_min h₁ h₂

private def harm (i : ℕ) := ((i:ℝ)+1)⁻¹

private theorem harm_sum (l : ℕ) :
    (∑ j ∈ Finset.range l, harm j) = (harmonic l : ℝ) := by
  simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,Nat.cast_add,Nat.cast_one,harm]

private theorem top_sum (hn : 2 ≤ n) (hh : 1 ≤ H n) :
    (∑ j ∈ Finset.Ico (k n) (K n), harm j) ≤ 1 + 2 * Real.sqrt (H n) := by
  have ht := H_pos hn
  have hu := harmonic_le_one_add_log (K n)
  have hl := log_le_harmonic_floor ((K n:ℝ) / H n) (by positivity)
  have hle := k_le hh
  have hK : 0 < (K n:ℝ) :=
    Nat.cast_pos.mpr (row_cutoff (t_pos (by omega : 0 < n)) (t_lt_one hn).le).1
  rw [Real.log_div hK.ne' ht.ne'] at hl
  have hsum := Finset.sum_range_add_sum_Ico harm hle
  rw [harm_sum, harm_sum] at hsum
  have he := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  rw [Real.log_sqrt ht.le] at he
  change Real.log ↑(K n) - Real.log (H n) ≤ (harmonic (k n):ℝ) at hl
  linarith

private theorem outer_eq (hh : 1 ≤ H n) :
    outer n = Finset.range (d n) ∪ Finset.Ico (k n) (K n) := by
  have hd := d_le n
  have hk := k_le hh
  ext j
  simp only [outer,middle, Finset.mem_sdiff, Finset.mem_range,Finset.mem_union, Finset.mem_Ico]
  omega

theorem harmonic_loss (hn : 2 ≤ n) (hh : 1 ≤ H n) :
    (∑ j ∈ outer n, ((j:ℝ)+1)⁻¹) ≤ 1 + 3 * Real.sqrt (H n) := by
  have hlow : (∑ j ∈ Finset.range (d n), harm j) ≤ Real.sqrt (H n) := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ =>
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j])).trans ?_
    rw [Finset.card_range,nsmul_eq_mul,mul_one]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hd : Disjoint (Finset.range (d n)) (Finset.Ico (k n) (K n)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact not_le_of_gt ((Finset.mem_range.mp hi).trans_le (d_le n)) (Finset.mem_Ico.mp hj).1
  change (∑ j ∈ outer n, harm j) ≤ _
  rw [outer_eq hh, Finset.sum_union hd]
  linarith [top_sum hn hh]

theorem discarded_mass :
    Tendsto (fun n => (∑ j ∈ outer n, ((j:ℝ)+1)⁻¹) / H n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => Real.sqrt (H n)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num)).comp Kernel.tendsto_H
  have he : Tendsto (fun n => 1/H n + 3/Real.sqrt (H n)) atTop (𝓝 0) := by
    simpa using (Kernel.tendsto_H.const_div_atTop 1).add (hs.const_div_atTop 3)
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (H_pos hn).le
  filter_upwards [eventually_ge_atTop 2,Kernel.tendsto_H.eventually
    (eventually_ge_atTop 1)] with n hn hh
  have hH := H_pos hn
  refine (div_le_div_of_nonneg_right (harmonic_loss hn hh) hH.le).trans_eq ?_
  have hp := Real.sqrt_pos.mpr hH
  field_simp
  nlinarith [Real.sq_sqrt hH.le]

def term (n : ℕ) (z : ℂ) (j : ℕ) (ω : ℕ → ℝ) :=
  rowWeight n z (Local.rows E n j ω)

def block (n : ℕ) (z : ℂ) (s : Finset ℕ) (ω : ℕ → ℝ) :=
  (Real.sqrt (t n / H n) : ℂ) *
    ((∑ j ∈ s, term n z j ω) - ∫ η, ∑ j ∈ s, term n z j η ∂μ)

def analytic (n : ℕ) (z : ℂ) := block n z (middle n)

def analyticPhase {D : ℕ} (x c : Fin D → ℝ) (n : ℕ) (ω : ℕ → ℝ) :=
  ∑ i, c i * (analytic n (x i : ℂ) ω).re

def rankValue (n l : ℕ) (ω : ℕ → ℝ) :=
  Vague.sorted (Vague.distinctRow l (t n) (RankTransfer.row E ω))

def rankPhase {r : ℕ} (b : Fin r → ℝ) (n l : ℕ) (ω : ℕ → ℝ) : ℝ :=
  Complex.arg (wave (∑ i, b i * rankValue n l ω i.val))

theorem wave_rankPhase {r : ℕ} (b : Fin r → ℝ) (n l : ℕ) (ω : ℕ → ℝ) :
    wave (rankPhase b n l ω) = wave (∑ i, b i * rankValue n l ω i.val) := by
  simpa only [wave_norm,Complex.ofReal_one,one_mul] using
    Complex.norm_mul_exp_arg_mul_I (wave (∑ i, b i * rankValue n l ω i.val))

end Window.Blocks
