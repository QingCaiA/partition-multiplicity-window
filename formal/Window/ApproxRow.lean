import Window.DeletionApprox
import Window.Modes

/-!
A deterministic bound for each rescaled independent row. Writing d=t(j+1)
and y=d⌊x/d⌋, the factor from a retained bin is √y times the exponential of
a shifted logarithm. We bound its difference from the unrounded mode by
a multiple of (1+x)/√H, with a constant uniform on each closed disk.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace Window.Approx
open Window.Model Window.Deletion Window.UnitModel

def mesh (n j : ℕ) : ℝ := t n * ((j:ℝ)+1)
def phase (n j : ℕ) (z : ℂ) := Complex.exp (z * (Modes.node n j : ℂ))
def deviation (n j : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  (Real.sqrt (mesh n j) : ℂ) * rowWeight n z ⌊x / mesh n j⌋₊ -
    phase n j z * (Real.sqrt x : ℂ)
def constant (R : ℝ) := Real.exp R ^ 2 * (8 + 8 * (R * Real.exp (5*R))^2)

variable {n j : ℕ} {x y R : ℝ} {z : ℂ}

theorem constant_pos (R : ℝ) : 0 < constant R := by unfold constant; positivity

theorem mesh_pos (hn : 0 < n) (j : ℕ) : 0 < mesh n j :=
  mul_pos (t_pos hn) (by positivity)

private theorem mesh_bounds (hn : 2 ≤ n) (hj : j ∈ Finset.range (K n)) :
    t n ≤ mesh n j ∧ mesh n j ≤ 2 / H n := by
  have ht := t_pos (show 0 < n by omega)
  have hep : 0 < eps n := Real.sqrt_pos.mpr ht
  have hH := H_pos hn
  have hh : Real.exp (H n / 2) = 1/eps n := by
    rw [H, Real.exp_half, Real.exp_log (by positivity : 0 < 1/t n), one_div, Real.sqrt_inv]
    exact (one_div _).symm
  have hlog : H n / 2 ≤ 1 / eps n := by linarith [Real.add_one_le_exp (H n / 2)]
  have hcut : (j:ℝ)+1 ≤ (K n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  have hj' : (j:ℝ)+1 ≤ 1/eps n := hcut.trans (Nat.floor_le (by positivity))
  refine ⟨le_mul_of_one_le_right ht.le (by linarith [Nat.cast_nonneg (α := ℝ) j]), ?_⟩
  refine (mul_le_mul_of_nonneg_left hj' ht.le).trans ?_
  rw [mul_one_div, show t n / eps n = eps n from by
    rw [div_eq_iff hep.ne', eps, Real.mul_self_sqrt ht.le]]
  rw [le_div_iff₀ hH]
  linarith [(le_div_iff₀ hep).mp hlog]

theorem phase_bound (hn : 2 ≤ n) (hj : j ∈ Finset.range (K n)) (hz : ‖z‖ ≤ R) :
    ‖phase n j z‖ ≤ Real.exp R := by
  have hv := Modes.node_in hn hj
  unfold phase
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hv.1)]
  exact (mul_le_of_le_one_right (norm_nonneg _) hv.2).trans hz

private theorem log_factor (hy : 0 < y) :
    Real.sqrt y * |Real.log y| ≤ 2*(1+y) := by
  have hp := Real.sqrt_pos.mpr hy
  have hu := Real.log_le_sub_one_of_pos hp
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  rw [Real.log_sqrt hy.le] at hu hl
  have h₁ := mul_le_mul_of_nonneg_left hu hp.le
  have h₂ := mul_le_mul_of_nonneg_left hl hp.le
  rw [mul_sub,mul_inv_cancel₀ hp.ne'] at h₂
  rcases le_total 0 (Real.log y) with h|h
  · rw [abs_of_nonneg h]
    nlinarith [Real.sq_sqrt hy.le]
  · rw [abs_of_nonpos h]
    nlinarith

private theorem exact_row (hn : 2 ≤ n) (j : ℕ) (z : ℂ) {m : ℕ} (hm : 0 < m) :
    (Real.sqrt (mesh n j) : ℂ) * (m : ℂ)^exponent n z =
      phase n j z * ((Real.sqrt (mesh n j * m) : ℂ) *
        Complex.exp (z * ((Real.log (mesh n j * m) / H n : ℝ) : ℂ))) := by
  have hp := mesh_pos (show 0 < n by omega) j
  have hmp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hH := H_pos hn
  have hnode : Modes.node n j + Real.log (mesh n j * m) / H n = Real.log m / H n := by
    have ht := t_pos (show 0 < n by omega)
    rw [Modes.node, Real.log_mul hp.ne' hmp.ne', mesh, Real.log_mul ht.ne' (by positivity)]
    have hlog : Real.log (t n) = - H n := by rw [H, one_div, Real.log_inv, neg_neg]
    rw [hlog]
    field_simp
    ring
  have he : (m : ℂ)^exponent n z = (Real.sqrt m : ℂ) *
      Complex.exp (z * ((Real.log m / H n : ℝ) : ℂ)) := by
    rw [show Real.sqrt (m:ℝ) = Real.exp (Real.log m / 2) by
      rw [Real.exp_half, Real.exp_log hmp]]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.ofReal_natCast,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hm.ne'), ← Complex.ofReal_log hmp.le]
    unfold exponent
    push_cast
    congr 1
    ring
  rw [he, ← hnode, Real.sqrt_mul hp.le, phase, Complex.ofReal_mul, Complex.ofReal_add,
    mul_add z, Complex.exp_add]
  ring

private theorem sqrt_gap (hy : 0 ≤ y) (hxy : y ≤ x) :
    (Real.sqrt x - Real.sqrt y)^2 ≤ x-y := by
  have h := Real.sqrt_le_sqrt hxy
  nlinarith [Real.sq_sqrt (hy.trans hxy), Real.sq_sqrt hy,
    mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg y)]

private theorem log_bounds (hn : 2 ≤ n) (hh : 1 ≤ H n) {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (hj : j ∈ Finset.range (K n)) :
    |Real.log (mesh n j * m)| ≤ 5 * H n := by
  have ht := t_pos (show 0 < n by omega)
  have hd := mesh_pos (show 0 < n by omega) j
  have hl : t n ≤ mesh n j * m := (mesh_bounds hn hj).1.trans
    (le_mul_of_one_le_right hd.le (by exact_mod_cast (show 1 ≤ m from hm)))
  have hd1 : mesh n j ≤ 2 := (mesh_bounds hn hj).2.trans (div_le_self (by norm_num) hh)
  have hu : mesh n j * m ≤ 2*(n:ℝ) :=
    mul_le_mul hd1 (Nat.cast_le.mpr hmn) (Nat.cast_nonneg _) (by norm_num)
  have hlo := Real.log_le_log ht hl
  have hup := Real.log_le_log (ht.trans_le hl) hu
  rw [Real.log_mul (show (2:ℝ) ≠ 0 by norm_num) (show (n:ℝ) ≠ 0 by positivity)] at hup
  have hlog : Real.log (t n) = - H n := by rw [H,one_div,Real.log_inv,neg_neg]
  have hl2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  exact abs_le.mpr ⟨by linarith, by linarith [Occupancy.log_scale hh]⟩

private theorem power_shift {h : ℝ} (hh : 0 < h) (hy : 0 < y) (hxy : y ≤ x)
    (hz : ‖z‖ ≤ R) (hl : |Real.log y| ≤ 5*h) :
    ‖(Real.sqrt y : ℂ) * (Complex.exp (z*((Real.log y / h:ℝ):ℂ)) - 1)‖ ≤
      2*(1+x)*(R * Real.exp (5*R)) / h := by
  let u := z*((Real.log y / h:ℝ):ℂ)
  have hp := (norm_nonneg z).trans hz
  have hu : ‖u‖ ≤ R * (|Real.log y| / h) := by
    unfold u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_right hz (by positivity)
  have hu5 : ‖u‖ ≤ 5*R := hu.trans (by
    rw [← mul_div_assoc,div_le_iff₀ hh]
    linarith [mul_le_mul_of_nonneg_left hl hp])
  have hex : ‖Complex.exp u - 1‖ ≤ ‖u‖ * Real.exp ‖u‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp u 1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (hex.trans
    (mul_le_mul hu (Real.exp_le_exp.mpr hu5) (Real.exp_pos _).le (by positivity)))
    (Real.sqrt_nonneg _)).trans ?_
  have hprod := (log_factor hy).trans (show 2*(1+y) ≤ 2*(1+x) by linarith)
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ R * Real.exp (5*R))) hh.le)
  exact le_of_eq (by ring)

private theorem tail_estimate (hn : 2 ≤ n) (hj : j ∈ Finset.range (K n))
    (hx : 0 ≤ x) (hbad : ⌊x / mesh n j⌋₊ ∉ Finset.Icc 1 n) :
    x ≤ 8 * (1+x)^2 / H n := by
  have ht := t_pos (show 0 < n by omega)
  have hd := mesh_pos (show 0 < n by omega) j
  have hH := H_pos hn
  have hlow := (mesh_bounds hn hj).1
  have hu := (mesh_bounds hn hj).2
  let m := ⌊x / mesh n j⌋₊
  by_cases hm : m = 0
  · have hh : x < ((m : ℝ)+1) * mesh n j :=
      (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
    rw [hm, Nat.cast_zero, zero_add, one_mul] at hh
    exact (hh.le.trans hu).trans (div_le_div_of_nonneg_right (by nlinarith) hH.le)
  have hmn : n ≤ m := le_of_not_gt fun hh =>
    hbad (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm, hh.le⟩)
  have hmx : (m:ℝ)*mesh n j ≤ x := (le_div_iff₀ hd).mp
    (Nat.floor_le (div_nonneg hx hd.le))
  have hx' : (n:ℝ)*t n ≤ x := (mul_le_mul (Nat.cast_le.mpr hmn) hlow ht.le
    (Nat.cast_nonneg _)).trans hmx
  have hnx : 1 ≤ 2*t n*x := by
    have ha := SizeLower.scale_identity (show 0 < n by omega)
    have hb := mul_le_mul_of_nonneg_left hx' ht.le
    nlinarith [Real.two_le_pi]
  have hHx : H n ≤ 4*x := by
    have h₁ := mul_le_mul_of_nonneg_right hnx hH.le
    have h₂ := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hH).mp (hlow.trans hu)) hx
    linarith
  rw [le_div_iff₀ hH]
  nlinarith [mul_le_mul_of_nonneg_left hHx hx]

private theorem retained {h : ℝ} (hh : 1 ≤ h) (hy : 0 < y) (hxy : y ≤ x)
    (hz : ‖z‖ ≤ R) (hl : |Real.log y| ≤ 5*h) (hw : x-y ≤ 2/h) :
    ‖(Real.sqrt y : ℂ) * Complex.exp (z*((Real.log y / h:ℝ):ℂ)) -
        (Real.sqrt x : ℂ)‖^2 ≤
      (8 + 8*(R*Real.exp (5*R))^2) * (1+x)^2 / h := by
  have hp : 0 < h := by linarith
  have hx := hy.trans_le hxy
  let Z := Complex.exp (z*((Real.log y / h:ℝ):ℂ))
  have h1 := power_shift hp hy hxy hz hl
  have h2 : ‖(Real.sqrt x : ℂ) - (Real.sqrt y : ℂ)‖ ^ 2 ≤ 2/h := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (sqrt_gap hy.le hxy).trans hw
  let A := 2*(1+x)*(R * Real.exp (5*R))
  have h3 : ‖(Real.sqrt y : ℂ) * Z - (Real.sqrt x : ℂ)‖ ≤
      A/h + ‖(Real.sqrt x : ℂ) - (Real.sqrt y : ℂ)‖ := by
    rw [show (Real.sqrt y : ℂ)*Z - (Real.sqrt x : ℂ) =
      Real.sqrt y * (Z-1) - ((Real.sqrt x : ℂ) - (Real.sqrt y : ℂ)) by ring]
    exact (norm_sub_le _ _).trans (add_le_add h1 le_rfl)
  have hs : (A/h)^2 ≤ A^2/h := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hp (by nlinarith)
  refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
  have he : (8 + 8*(R*Real.exp (5*R))^2) * (1+x)^2 / h =
      8 * (1+x)^2/h + 2*(A^2/h) := by unfold A; ring
  rw [he]
  have h4 : 4/h ≤ 8 * (1+x)^2/h := div_le_div_of_nonneg_right (by nlinarith) hp.le
  have aux (a b : ℝ) : (a+b)^2 ≤ 2*b^2 + 2*a^2 := by nlinarith [sq_nonneg (a-b)]
  refine (aux _ _).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hs (by norm_num)))
  exact (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2)).trans
    ((show 2 * (2/h) = 4/h by ring).trans_le h4)

theorem error_bound (hn : 2 ≤ n) (hh : 1 ≤ H n) (hj : j ∈ Finset.range (K n))
    (hz : ‖z‖ ≤ R) (hx : 0 ≤ x) :
    ‖deviation n j z x‖^2 ≤ constant R * (1+x)^2 / H n := by
  have hd := mesh_pos (show 0 < n by omega) j
  have hH := H_pos hn
  let m := ⌊x / mesh n j⌋₊
  have hb := pow_le_pow_left₀ (norm_nonneg _) (phase_bound hn hj hz) 2
  unfold deviation rowWeight
  rw [constant, mul_assoc, mul_div_assoc]
  split
  · rename_i hgood
    have hm : 0 < m := (Finset.mem_Icc.mp hgood).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp hgood).2
    have hxy : mesh n j * m ≤ x := by
      rw [mul_comm]
      exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hx hd.le))
    have hw : x - mesh n j * m ≤ 2/H n := by
      have hf : x < ((m:ℝ)+1) * mesh n j := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
      linarith [(mesh_bounds hn hj).2]
    rw [exact_row hn j z hm, ← mul_sub, norm_mul, mul_pow]
    exact mul_le_mul hb (retained hh (by positivity) hxy hz
      (log_bounds hn hh hm hmn hj) hw) (sq_nonneg _) (by positivity)
  · rename_i hbad
    rw [mul_zero,zero_sub,norm_neg,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg x),Real.sq_sqrt hx]
    refine mul_le_mul hb ((tail_estimate hn hj hx hbad).trans ?_) hx (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)) hH.le

end Window.Approx
