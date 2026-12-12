import Window.Stable
import Window.Predictable
import Window.BlocksData

/-! The martingale Gaussian limit is stable under multiplication by a bounded
phase depending on the first k rows. Both the phase and k may depend on n. -/
open MeasureTheory Filter Real ProbabilityTheory
open scoped Topology Classical
noncomputable section
namespace Window.Stability
open Window UnitModel Model Localization Deletion Predictable Fourier

abbrev Sample := ℕ → ℝ
def M := Local.rows E
def S (n : ℕ) := Finset.Icc 1 n
def U (n : ℕ) (f : Vague.Test) := mart (M n) (t n) (S n) (coeffs E n f) (RankTransfer.J n)
def v (n : ℕ) (f : Vague.Test) := ∫ ω, V E n f ω ∂μ
def past (g : ℕ → Sample → ℝ) := ∀ᶠ n in atTop, Past (M n) (Blocks.k n) (g n)
def transform (g : ℕ → Sample → ℝ) (n : ℕ) := ∫ ω, wave (g n ω) ∂μ
def error (n : ℕ) (f : Vague.Test) :=
  ∫ ω, |V E n f ω - v n f| ∂μ

theorem geom {n : ℕ} (hn : 0<n) : GeometricRows μ (M n) (t n) :=
  rows_of_exponentials unit_rows.scaled (t_pos hn)

theorem predictable (n : ℕ) (f : Vague.Test) :
    ∀ j, ∀ m ∈ S n, Past (M n) j (coeffs E n f j m) :=
  weighted_past _ _ _ _ _ _

theorem past_zero : past (fun _ _ => 0) := Eventually.of_forall fun _ => Past.const 0

theorem mart_past_last (n : ℕ) (f : Vague.Test) : Past (M n) (RankTransfer.J n) (U n f) :=
  mart_past _ (predictable n f) _

theorem mart_zero {n : ℕ} (hn : 0<n) (f : Vague.Test) :
    (∫ ω, U n f ω ∂μ) = 0 := mart_mean (geom hn) (predictable n f) _

theorem mart_second {n : ℕ} (hn : 0<n) (f : Vague.Test) :
    Integrable (fun ω => U n f ω ^ 2) μ ∧ (∫ ω, U n f ω ^ 2 ∂μ) = v n f := by
  refine ⟨(mart_past_last n f).sq.int (geom hn), ?_⟩
  change (∫ ω, U n f ω ^ 2 ∂μ) =
    ∫ ω, total (M n) (t n) (S n) (coeffs E n f) (RankTransfer.J n) ω ∂μ
  rw [expected_total (geom hn) (predictable n f)]
  change (∫ ω, U n f ω ^ 2 ∂μ) = variance (U n f) μ
  rw [variance_of_integral_eq_zero ((mart_past_last n f).meas (geom hn)).aemeasurable
      (mart_zero hn f)]

theorem stable_limit (f : Vague.Test) {g : ℕ → Sample → ℝ} (hg : past g) :
    Tendsto (fun n => (∫ ω, wave (g n ω + U n f ω) ∂μ) -
      (exp (-v n f/2) : ℂ) * transform g n) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := bounds unit_rows f
  let δ := fun n => B * √(eps n)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, eps] using RankTransfer.mesh_zero.sqrt.sqrt.const_mul B
  have hK : Tendsto (fun n => (Blocks.k n:ℝ) * δ n ^ 2) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => eps n * (Blocks.k n : ℝ) * B^2) atTop (𝓝 0) := by
      simpa using Blocks.k_small.mul_const (B^2)
    apply hh.congr
    intro n
    have hp : 0 ≤ eps n := sqrt_nonneg _
    simp only [δ,mul_pow,sq_sqrt hp]
    ring
  have he : Tendsto (error · f) atTop (𝓝 0) := concentration unit_rows f
  have hl := ((he.const_mul (exp (B/2))).add
    (((hδ.const_mul 5).const_mul (exp (B/2))).mul_const B)).add
    ((hK.const_mul (exp (B/2))).add (hK.sqrt.const_mul 2))
  simp only [mul_zero, zero_mul, add_zero, sqrt_zero] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [hg,hb,eventually_gt_atTop 0, Kernel.tendsto_H.eventually (eventually_ge_atTop 1),
    hδ.eventually (ge_mem_nhds zero_lt_one)] with n hn hb' hn0 hh hd
  exact Martingale.stable (geom hn0) (predictable n f) hn
    (Blocks.k_le_J hn0 hh) hB.le (mul_nonneg hB.le (sqrt_nonneg _)) hd
    hb'.1 hb'.2.1 hb'.2.2

theorem mart_char (f : Vague.Test) :
    Tendsto (fun n => (∫ ω, wave (U n f ω) ∂μ) - (exp (-v n f/2) : ℂ)) atTop (𝓝 0) := by
  simpa [transform, show wave 0 = 1 by simp [wave]] using stable_limit f past_zero

theorem transform_bound {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (g : Ω' → ℝ) : ‖∫ ω, wave (g ω) ∂ν‖ ≤ 1 := by
  simpa using (norm_integral_le_of_norm_le (μ := ν) (integrable_const (1:ℝ))
    (f := fun ω => wave (g ω)) (Eventually.of_forall fun _ => (wave_norm _).le))

theorem asymptotic_independence (f : Vague.Test) {g : ℕ → Sample → ℝ} (hg : past g) :
    Tendsto (fun n => (∫ ω, wave (g n ω + U n f ω) ∂μ) -
      transform g n * ∫ ω, wave (U n f ω) ∂μ) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => transform g n *
      ((∫ ω, wave (U n f ω) ∂μ) - (exp (-v n f/2) : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_
      (tendsto_zero_iff_norm_tendsto_zero.mp (mart_char f))
    intro n
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (transform_bound _)
  have he := (stable_limit f hg).sub hm
  rw [sub_zero] at he
  exact he.congr (fun n => by ring)

end Window.Stability
