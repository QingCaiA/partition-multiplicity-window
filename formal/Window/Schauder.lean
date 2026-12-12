import Window.Targets
import Window.FourierProduct
import Window.CentralRow

/-!
# Dyadic Schauder functions and their covariance

Binary words index repeated left/right subdivisions. At each level only
one branch contributes at a given time. The covariance error is bounded
by 2⁻ⁿ after n levels, uniformly over both times in [0,1].
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
namespace Window.Schauder

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Index := Option (Σ n : ℕ, Word n)
abbrev Sample := Index → ℝ

def rho := Real.sqrt (1/2)

theorem rho_pos : 0 < rho := Real.sqrt_pos.mpr (by norm_num)
theorem rho_sq : rho^2 = 1/2 := Real.sq_sqrt (by norm_num)
theorem rho_lt_one : rho < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)

def L (x : ℝ) := min (2*x) 1
def R (x : ℝ) := max (2*x-1) 0
def tent (x : ℝ) := max 0 (min x (1-x))

/-- Primitive recursion keeps the computation rules in the kernel. -/
def hat : (n : ℕ) → Word n → ℝ → ℝ :=
  Nat.rec (motive := fun n => Word n → ℝ → ℝ) (fun _ x => tent x)
    (fun _ f w x => rho * f (fun i => w i.succ) (if w 0 then L x else R x))

theorem hat_base (w : Word 0) (x : ℝ) : hat 0 w x = tent x := rfl

theorem hat_step (n : ℕ) (w : Word (n+1)) (x : ℝ) :
    hat (n+1) w x = rho * hat n (fun i => w i.succ) (if w 0 then L x else R x) := rfl

theorem continuous_hat (n : ℕ) (w : Word n) : Continuous (hat n w) := by
  induction n with
  | zero =>
    change Continuous tent
    unfold tent
    fun_prop
  | succ n ih =>
    change Continuous (fun x => rho * hat n (fun i => w i.succ)
      (if w 0 then L x else R x))
    apply continuous_const.mul
    refine (ih _).comp ?_
    by_cases h : w 0 = true
    · simp only [h, if_true, L]; fun_prop
    · simp [h, R]; fun_prop

@[simp] theorem hat_zero (n : ℕ) (w : Word n) : hat n w 0 = 0 := by
  induction n with
  | zero => norm_num [hat_base, tent]
  | succ n ih => simp [hat_step, L, R, ih]

@[simp] theorem hat_one (n : ℕ) (w : Word n) : hat n w 1 = 0 := by
  induction n with
  | zero => norm_num [hat_base, tent]
  | succ n ih => norm_num [hat_step, L, R, ih]

private theorem branches (n : ℕ) (F : Word (n+1) → ℝ) :
    ∑ w, F w =
      (∑ v : Word n, F (Fin.cons true v)) + ∑ v : Word n, F (Fin.cons false v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp F,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

private theorem branch_left (n : ℕ) (w : Word n) (x : ℝ) :
    hat (n+1) (Fin.cons true w) x = rho * hat n w (L x) := by
  simp [hat_step]

private theorem branch_right (n : ℕ) (w : Word n) (x : ℝ) :
    hat (n+1) (Fin.cons false w) x = rho * hat n w (R x) := by
  simp [hat_step]

theorem hat_bound (n : ℕ) (x : ℝ) : ∑ w : Word n, |hat n w x| ≤ rho^n := by
  induction n generalizing x with
  | zero =>
    simp only [hat_base, Finset.sum_const, Finset.card_univ, Word, Fintype.card_fun,
      Fintype.card_fin, pow_zero, one_smul]
    unfold tent
    rw [abs_of_nonneg (le_max_left _ _)]
    apply max_le zero_le_one
    exact min_le_iff.mpr (by rcases le_total x 1 with a|a; exact Or.inl a; right; linarith)
  | succ n ih =>
    rw [branches, pow_succ']
    simp_rw [branch_left, branch_right, abs_mul, abs_of_pos rho_pos, ← Finset.mul_sum]
    rcases le_total x (1/2) with hx|hx
    · have h : R x = 0 := max_eq_right (by linarith)
      simp only [h, hat_zero, abs_zero, Finset.sum_const_zero, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (ih _) rho_pos.le
    · have h : L x = 1 := min_eq_right (by linarith)
      simp only [h, hat_one, abs_zero, Finset.sum_const_zero, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_left (ih _) rho_pos.le

/-- Covariance of a unit bridge that vanishes at the end points. -/
def bridge (x y : ℝ) := min x y - x*y

private theorem left_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : L x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (by linarith [hx.1]) zero_le_one, min_le_right _ _⟩

private theorem right_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : R x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _, max_le (by linarith [hx.2]) zero_le_one⟩

private theorem bridge_subdivision_le {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    bridge x y = tent x * tent y + (bridge (L x) (L y) + bridge (R x) (R y))/2 := by
  have hL : L x ≤ L y := min_le_min (by linarith) le_rfl
  have hR : R x ≤ R y := max_le_max (by linarith) le_rfl
  unfold bridge
  rw [min_eq_left hxy, min_eq_left hL, min_eq_left hR]
  have he : ∀ z ∈ Icc (0:ℝ) 1, tent z = min z (1-z) := by
    intro z hz
    exact max_eq_right (le_min hz.1 (sub_nonneg.mpr hz.2))
  rw [he x hx, he y hy]
  unfold L R
  rcases le_total y (1/2) with h|h
  · rw [min_eq_left (by linarith : x ≤ 1-x), min_eq_left (by linarith : y ≤ 1-y),
        min_eq_left (by linarith : 2*x ≤ 1), min_eq_left (by linarith : 2*y ≤ 1),
        max_eq_right (by linarith : 2*x-1 ≤ 0), max_eq_right (by linarith : 2*y-1 ≤ 0)]
    ring
  rcases le_total x (1/2) with k|k
  · rw [min_eq_left (by linarith : x ≤ 1-x), min_eq_right (by linarith : 1-y ≤ y),
        min_eq_left (by linarith : 2*x ≤ 1), min_eq_right (by linarith : 1 ≤ 2*y),
        max_eq_right (by linarith : 2*x-1 ≤ 0)]
    ring
  · rw [min_eq_right (by linarith : 1-x ≤ x), min_eq_right (by linarith : 1-y ≤ y),
        min_eq_right (by linarith : 1 ≤ 2*x), min_eq_right (by linarith : 1 ≤ 2*y),
        max_eq_left (by linarith : 0 ≤ 2*x-1), max_eq_left (by linarith : 0 ≤ 2*y-1)]
    ring

theorem bridge_subdivision {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    bridge x y = tent x * tent y + (bridge (L x) (L y) + bridge (R x) (R y))/2 := by
  rcases le_total x y with h|h
  · exact bridge_subdivision_le hx hy h
  have comm : ∀ a b, bridge a b = bridge b a := by
    intro a b; unfold bridge; rw [min_comm,mul_comm]
  rw [comm x y, comm (L x) (L y), comm (R x) (R y), mul_comm (tent x)]
  exact bridge_subdivision_le hy hx h

def levelCov (n : ℕ) (x y : ℝ) := ∑ w : Word n, hat n w x * hat n w y
def approx (n : ℕ) (x y : ℝ) := ∑ k ∈ Finset.range n, levelCov k x y
def error (n : ℕ) (x y : ℝ) := bridge x y - approx n x y

private theorem level_cov_succ (k : ℕ) (x y : ℝ) :
    levelCov (k+1) x y = (levelCov k (L x) (L y) + levelCov k (R x) (R y))/2 := by
  have hmul (a b : ℝ) : rho*a*(rho*b) = (a*b)/2 := by
    rw [show rho*a*(rho*b) = rho^2*(a*b) by ring, rho_sq]
    ring
  unfold levelCov
  rw [branches]
  simp_rw [branch_left, branch_right, hmul, ← Finset.sum_div]
  ring

private theorem approx_succ (n : ℕ) (x y : ℝ) :
    approx (n+1) x y = tent x*tent y + (approx n (L x) (L y) + approx n (R x) (R y))/2 := by
  have hzero : levelCov 0 x y = tent x * tent y := by
    simp [levelCov, hat_base, Word, Fintype.card_fun]
  unfold approx
  rw [Finset.sum_range_succ', hzero]
  simp_rw [level_cov_succ, ← Finset.sum_div, Finset.sum_add_distrib]
  ring

theorem error_succ (n : ℕ) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    error (n+1) x y = (error n (L x) (L y) + error n (R x) (R y))/2 := by
  unfold error
  rw [bridge_subdivision hx hy, approx_succ]
  ring

private theorem endpoint_zero (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    error n 0 y = 0 := by simp [error, bridge, approx, levelCov, min_eq_left hy.1]

private theorem endpoint_one (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    error n 1 y = 0 := by simp [error, bridge, approx, levelCov, min_eq_right hy.2]

theorem error_bound (n : ℕ) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |error n x y| ≤ (1/2:ℝ)^n := by
  induction n generalizing x y with
  | zero =>
    simp only [error, approx, Finset.range_zero, Finset.sum_empty, sub_zero, bridge, pow_zero]
    have h0 : x*y ≤ min x y := le_min (mul_le_of_le_one_right hx.1 hy.2)
      (mul_le_of_le_one_left hy.1 hx.2)
    rw [abs_of_nonneg (sub_nonneg.mpr h0)]
    exact (sub_le_self _ (mul_nonneg hx.1 hy.1)).trans ((min_le_left _ _).trans hx.2)
  | succ n ih =>
    rw [error_succ n hx hy, pow_succ]
    rcases le_total x (1/2) with h|h
    · rw [show R x = 0 from max_eq_right (by linarith),
        endpoint_zero n (right_mem hy), add_zero, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [ih (left_mem hx) (left_mem hy)]
    · rw [show L x = 1 from min_eq_right (by linarith),
        endpoint_one n (left_mem hy), zero_add, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [ih (right_mem hx) (right_mem hy)]

/-- The root variable and the first n complete dyadic levels. -/
def nodes (n : ℕ) : Finset Index :=
  insert none (((Finset.range n).sigma (fun k => (Finset.univ : Finset (Word k)))).image some)

def basis : Index → ℝ → ℝ
  | none => id
  | some ⟨k,w⟩ => hat k w

theorem continuous_basis (i : Index) : Continuous (basis i) := by
  rcases i with _|⟨k,w⟩
  · exact continuous_id
  exact continuous_hat k w

theorem sum_nodes (n : ℕ) (f : Index → ℝ) :
    (∑ i ∈ nodes n, f i) = f none + ∑ k ∈ Finset.range n, ∑ w : Word k, f (some ⟨k,w⟩) := by
  unfold nodes
  rw [Finset.sum_insert (by simp), Finset.sum_image (by
    intro a _ b _ h
    exact Option.some.inj h)]
  exact congrArg (f none + ·) (Finset.sum_sigma _ _ (fun z => f (some z)))

/-- The finite Gaussian kernel converges to the Brownian covariance. -/
theorem covariance_limit {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => ∑ i ∈ nodes n, basis i x * basis i y)
      atTop (𝓝 (min x y)) := by
  have hz : Tendsto (fun n => error n x y) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num))
    exact Eventually.of_forall fun n => error_bound n hx hy
  have h := (tendsto_const_nhds (x := min x y)).sub hz
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [sum_nodes]
  change min x y - (min x y - x*y - approx n x y) = x*y + approx n x y
  ring

def level (ω : Sample) (k : ℕ) (x : ℝ) := ∑ w : Word k, hat k w x * ω (some ⟨k,w⟩)

theorem continuous_level (ω : Sample) (k : ℕ) : Continuous (level ω k) :=
  continuous_finset_sum _ fun w _ => (continuous_hat k w).mul continuous_const

theorem level_bound {ω : Sample} {k : ℕ}
    (hb : ∀ w : Word k, |ω (some ⟨k,w⟩)| ≤ k) (x : ℝ) :
    ‖level ω k x‖ ≤ (k:ℝ) * rho^k := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hat_bound k x) (Nat.cast_nonneg k))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb w) (abs_nonneg _)

end Window.Schauder
