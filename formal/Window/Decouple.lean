import Window.Stability
import Window.BlocksRank

/-! Asymptotic independence by early-row tests of the occupancy martingale.
The approximation estimates are in the L¹ distance of the phases and are
unaffected by any deterministic recentering. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology Classical
namespace Window.Decouple
open UnitModel Stability Fourier Blocks
abbrev Phase := Sample → ℝ
def mag (u : Phase) := ∫ ω, wave (u ω) ∂μ
def gap (a b u : Phase) :=
  (∫ ω, wave (a ω) * wave (b ω) * wave (u ω) ∂μ) - mag a * mag b * mag u
def cost (a b : Phase) := ∫ ω, ‖wave (a ω) - wave (b ω)‖ ∂μ

private theorem pair {x y a b : ℂ} (hx : ‖x‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖x*y - a*b‖ ≤ ‖x-a‖ + ‖y-b‖ := by
  rw [show x*y - a*b = (x-a)*b + x*(y-b) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hb)
    (mul_le_of_le_one_left (norm_nonneg _) hx)

private theorem int (x : Phase) (hx : Measurable x) :
    Integrable (fun ω => wave (x ω)) μ :=
  (integrable_const (1:ℝ)).mono' (wave_continuous.measurable.comp hx).aestronglyMeasurable
    (Eventually.of_forall fun _ => (wave_norm _).le)

private theorem mag_sub {x y : Phase} (hx : Measurable x) (hy : Measurable y) :
    ‖mag x - mag y‖ ≤ cost x y := by
  rw [mag, mag, ← integral_sub (int x hx) (int y hy)]
  exact norm_integral_le_integral_norm _

theorem gap_change {a b u a' b' : Phase}
    (ha : Measurable a) (hb : Measurable b) (hu : Measurable u)
    (ha' : Measurable a') (hb' : Measurable b') :
    ‖gap a b u - gap a' b' u‖ ≤ 2 * (cost a a' + cost b b') := by
  have h₁ := (int a ha).sub (int a' ha')
  have h₂ := (int b hb).sub (int b' hb')
  let F := fun ω => wave (a ω) * wave (b ω) * wave (u ω)
  let G := fun ω => wave (a' ω) * wave (b' ω) * wave (u ω)
  have hf : Integrable F μ := by
    simp only [F,← wave_add]
    exact int _ ((ha.add hb).add hu)
  have hg : Integrable G μ := by
    simp only [G,← wave_add]
    exact int _ ((ha'.add hb').add hu)
  have hleft : ‖(∫ ω, F ω ∂μ) - ∫ ω, G ω ∂μ‖ ≤ cost a a' + cost b b' := by
    rw [← integral_sub hf hg]
    have h : Integrable (fun ω => ‖wave (a ω)-wave (a' ω)‖ + ‖wave (b ω)-wave (b' ω)‖) μ :=
      h₁.norm.add h₂.norm
    refine (norm_integral_le_of_norm_le h ?_).trans_eq ?_
    · filter_upwards with ω
      unfold F G
      rw [← sub_mul, norm_mul, wave_norm, mul_one]
      exact pair (wave_norm _).le (wave_norm _).le
    · exact integral_add h₁.norm h₂.norm
  have hright : ‖mag a*mag b*mag u - mag a'*mag b'*mag u‖ ≤ cost a a' + cost b b' := by
    rw [← sub_mul,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (transform_bound u)).trans ?_
    exact (pair (transform_bound a) (transform_bound b')).trans
      (add_le_add (mag_sub ha ha') (mag_sub hb hb'))
  unfold gap
  rw [sub_sub_sub_comm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hleft hright)

theorem shifted (a b u : Phase) (α β : ℝ) :
    ‖gap (fun ω => a ω - α) b (fun ω => u ω - β)‖ = ‖gap a b u‖ := by
  have he : gap (fun ω => a ω - α) b (fun ω => u ω - β) =
      (wave (-α) * wave (-β)) * gap a b u := by
    unfold gap mag
    simp only [sub_eq_add_neg, wave_add]
    have hi (ω : Sample) :
        wave (a ω) * wave (-α) * wave (b ω) * (wave (u ω) * wave (-β)) =
          (wave (a ω)*wave (b ω)*wave (u ω)) * (wave (-α)*wave (-β)) := by ring
    simp_rw [hi]
    rw [integral_mul_const, integral_mul_const, integral_mul_const]
    ring
  rw [he,norm_mul,norm_mul,wave_norm,wave_norm,one_mul,one_mul]

variable {r D : ℕ}

def middle (x c : Fin D → ℝ) (n : ℕ) := analyticPhase x c n
def first (b : Fin r → ℝ) (n : ℕ) := rankPhase b n (d n)
def longA (x c : Fin D → ℝ) (n : ℕ) (ω : Sample) :=
  ∑ i, c i * (Estimates.F μ E n ω (x i:ℂ)).re
def longR (b : Fin r → ℝ) (n : ℕ) := rankPhase b n (RankTransfer.J n)

theorem short_gap (x c : Fin D → ℝ) (b : Fin r → ℝ) (f : Vague.Test) :
    Tendsto (fun n => gap (middle x c n) (first b n) (U n f)) atTop (𝓝 0) := by
  let g := fun n ω => middle x c n ω + first b n ω
  have hg : past g := Eventually.of_forall fun n =>
    (analyticPhase_past x c n).add ((rankPhase_past b n (d n)).mono (d_le n))
  refine (asymptotic_independence f hg).congr ?_
  intro n
  have he : transform g n = mag (middle x c n) * mag (first b n) := by
    simp only [transform,g,wave_add]
    exact separated x c b n
  rw [he]
  simp only [wave_add,gap,g,mag]

theorem long_gap_of_error (x c : Fin D → ℝ) (b : Fin r → ℝ) (f : Vague.Test)
    (he : Tendsto (fun n => cost (longA x c n) (middle x c n)) atTop (𝓝 0)) :
    Tendsto (fun n => gap (longA x c n) (longR b n) (U n f)) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => cost (longR b n) (first b n)) atTop (𝓝 0) := rank_error b
  have hz := (he.add hb).const_mul 2
  rw [zero_add,mul_zero] at hz
  apply (short_gap x c b f).congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hm : Measurable (longA x c n) :=
    Finset.measurable_sum _ fun i _ =>
      (Complex.continuous_re.measurable.comp (Approx.f_meas unit_rows hn (x i : ℂ))).const_mul _
  rw [dist_comm,dist_eq_norm]
  exact gap_change hm ((rankPhase_past b n _).meas (geom hn))
    ((mart_past_last n f).meas (geom hn)) ((analyticPhase_past x c n).meas (geom hn))
    ((rankPhase_past b n _).meas (geom hn))

end Window.Decouple
