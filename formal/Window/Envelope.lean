import Window.Damping
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
A single integrable majorant on the growing rescaled Fourier intervals.
After normalization the row bound has exponent min(u²,1/t). In the second
regime, the full interval has u² ≤ π²/t³, so a cubic lower bound for exp
absorbs its growth.
-/
noncomputable section
open Filter MeasureTheory Real
open scoped Topology
namespace Window.Envelope
open Window.Local Window.Model Window.Fourier

private def constant (c : ℝ) := 1 + 1/c + π^2 * (3/c)^3

private theorem cubic {x : ℝ} (hx : 0 ≤ x) : (x/3)^3 ≤ exp x := by
  have h : x/3 ≤ exp (x/3) := by linarith [Real.add_one_le_exp (x/3)]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ x/3) h 3
  rw [← Real.exp_nat_mul, show (↑(3:ℕ):ℝ) * (x/3) = x by push_cast; ring] at hh
  exact hh

private theorem envelope {c t u : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hu : u^2 ≤ π^2 / t^3) :
    exp (-c * min (u^2) (1/t)) ≤ constant c * (1 + u^2)⁻¹ := by
  let v := min (u^2) (1/t)
  have hv : 0 ≤ v := le_min (sq_nonneg _) (by positivity)
  have he : 1 ≤ exp (c*v) := one_le_exp_iff.mpr (mul_nonneg hc.le hv)
  have h₂ : u^2 ≤ (1/c + π^2 * (3/c)^3) * exp (c*v) := by
    rw [add_mul]
    rcases le_total (u^2) (1/t) with h|h
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      have he' : c*u^2 ≤ exp (c*v) := by
        unfold v
        rw [min_eq_left h]
        linarith [Real.add_one_le_exp (c*u^2)]
      rw [one_div, le_inv_mul_iff₀ hc]
      exact he'
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      have he' := cubic (mul_nonneg hc.le hv)
      refine hu.trans ?_
      calc
        _ = π^2 * (3/c)^3 * (c*v/3)^3 := by
          unfold v
          rw [min_eq_right h]
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he' (by positivity)
  have hh : 1+u^2 ≤ constant c * exp (c*v) := by
    unfold constant
    rw [add_assoc, add_mul, one_mul]
    exact add_le_add he h₂
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (Real.exp_pos _),
    div_mul_eq_mul_div, one_le_div (by positivity)]
  exact hh

theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  have ht := Model.t_pos hn
  unfold scale Model.eps
  positivity

theorem scale_sq {n : ℕ} (hn : 0 < n) : scale n ^ 2 = (Model.t n)^3 := by
  unfold scale Model.eps
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (Model.t_pos hn).le]

/-- Uniformly in the choice of cutoff, centering has no effect on damping. -/
theorem scaled_bound :
    ∃ g : ℝ → ℝ, Integrable g ∧ (∀ u, 0 ≤ g u) ∧
      ∀ᶠ n in atTop, ∀ start : ℕ, start = 0 ∨ start = RankTransfer.J n →
        ∀ u : ℝ, -Real.pi / scale n < u → u ≤ Real.pi / scale n →
          ‖centered n start (scale n * u)‖ ≤ g u := by
  obtain ⟨c,hc,hD⟩ := Window.Damping.whole_circle
  refine ⟨fun u => constant c * (1 + u^2)⁻¹,
    integrable_inv_one_add_sq.const_mul _, fun u => ?_, ?_⟩
  · unfold constant
    positivity
  filter_upwards [hD, eventually_gt_atTop 0] with n hn hn'
  intro start hs u hlo hhi
  have hp := scale_pos hn'
  have ht := Model.t_pos hn'
  have hθ : |scale n * u| ≤ π := by
    rw [mul_comm, abs_le]
    exact ⟨((div_lt_iff₀ hp).mp hlo).le, (le_div_iff₀ hp).mp hhi⟩
  have hu := pow_le_pow_left₀ (abs_nonneg _) hθ 2
  rw [sq_abs, mul_pow, scale_sq hn'] at hu
  have hu' : u^2 ≤ π^2 / (Model.t n)^3 := (le_div_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact hu)
  unfold centered
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine (hn start hs (scale n * u) hθ).trans ?_
  rw [mul_pow, scale_sq hn', mul_div_cancel_left₀ _ (pow_pos ht 3).ne']
  exact envelope hc ht hu'

end Window.Envelope
