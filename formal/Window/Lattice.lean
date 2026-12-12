import Window.FourierInversion
import Window.GaussianInversion
import Window.CentralLimit
import Window.Envelope

/-!
Equation (2) uniformly on the integer lattice. The error is an L¹ norm
independent of the lattice site. Taking the sum of the full and truncated
errors gives one bound valid for both cutoffs at once.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Window.Fourier
open Window.UnitModel Window.Local
variable {n : ℕ}

def gauss (u : ℝ) : ℂ := Complex.exp (((-V*u^2/2:ℝ) : ℂ))

theorem positive_V : 0 < V := by unfold V; positivity

theorem gauss_integrable : Integrable gauss := by
  have h := integrable_exp_neg_mul_sq (half_pos positive_V)
  have hc : Continuous gauss := by unfold gauss; fun_prop
  apply h.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun u => by
    rw [gauss, Complex.norm_exp, Complex.ofReal_re]
    exact le_of_eq (congrArg Real.exp (by ring))

theorem in_band (u : ℝ) : ∀ᶠ n in atTop, u ∈ band n := by
  have hz : Tendsto scale atTop (𝓝 0) := by
    simpa [scale, Model.eps] using (Real.continuous_sqrt.continuousAt.tendsto.comp
      RankTransfer.mesh_zero).pow 3
  have hu : Tendsto (fun n => u * scale n) atTop (𝓝 0) := by simpa using hz.const_mul u
  filter_upwards [eventually_gt_atTop 0,
    hu.eventually (lt_mem_nhds (neg_neg_of_pos Real.pi_pos)),
    hu.eventually (gt_mem_nhds Real.pi_pos)] with n hn h₁ h₂
  exact ⟨(div_lt_iff₀ (scale_pos hn)).mpr h₁, ((lt_div_iff₀ (scale_pos hn)).mpr h₂).le⟩

def err (n start : ℕ) := (∫ u : ℝ, ‖windowed n start u - gauss u‖) / (2*Real.pi)

theorem err_nonneg (n start : ℕ) : 0 ≤ err n start :=
  div_nonneg (integral_nonneg fun _ => norm_nonneg _) Real.two_pi_pos.le

theorem err_zero (s : ℕ → ℕ) (hs : ∀ n, s n = 0 ∨ s n = RankTransfer.J n) :
    Tendsto (fun n => err n (s n)) atTop (𝓝 0) := by
  obtain ⟨g,hg,hpos,hb⟩ := Envelope.scaled_bound
  suffices h : Tendsto (fun n => ∫ u : ℝ, ‖windowed n (s n) u - gauss u‖)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) by
    simpa [err] using h.div_const (2*Real.pi)
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u => g u + ‖gauss u‖) _ _ (hg.add gauss_integrable.norm)
  · filter_upwards with u
    have hw : Tendsto (fun n => windowed n (s n) u) atTop (𝓝 (gauss u)) := by
      refine (Central.central_limit s hs u).congr' ?_
      filter_upwards [in_band u] with n hn
      rw [windowed, Set.indicator_of_mem hn]
    simpa using (hw.sub_const (gauss u)).norm
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact ((windowed_integrable hn (s n)).sub gauss_integrable).norm.aestronglyMeasurable
  · filter_upwards [hb] with n hn
    filter_upwards with u
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    by_cases hu : u ∈ band n
    · rw [windowed, Set.indicator_of_mem hu]
      exact hn _ (hs n) u hu.1 hu.2
    · rw [windowed, Set.indicator_of_not_mem hu, norm_zero]
      exact hpos u

theorem error_bound (hn : 0 < n) (start : ℕ) (a : ℤ) :
    |μ.real (event E n start a) / scale n -
        height * Real.exp (-(distance μ E n start a)^2 / 2)| ≤ err n start := by
  let y := offset n start a
  let P := fun u => wave (u*y)
  have hi (f : ℝ → ℂ) (hf : Integrable f) : Integrable (fun u => f u * P u) := by
    have hc : Continuous P := wave_continuous.comp (continuous_id.mul continuous_const)
    exact hf.norm.mono' (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Eventually.of_forall fun u => by rw [norm_mul, show ‖P u‖ = 1 from wave_norm _, mul_one])
  let A := μ.real (event E n start a) / scale n
  let B := height * Real.exp (-(distance μ E n start a)^2/2)
  have hG : (∫ u : ℝ, gauss u * P u) = ((2 * Real.pi * B : ℝ) : ℂ) := by
    have hy : y / Real.sqrt V = -distance μ E n start a := by
      unfold y offset distance mean
      ring
    unfold gauss P
    rw [gaussian_integral y, hy, neg_sq]
  have hnrm : 2*Real.pi * |A-B| =
      ‖∫ u : ℝ, windowed n start u * P u - gauss u * P u‖ := by
    rw [integral_sub (hi _ (windowed_integrable hn start)) (hi _ gauss_integrable),
      hG, show (∫ u : ℝ, windowed n start u * P u) = ((2 * Real.pi * A : ℝ) : ℂ)
        from scaled_inversion hn start a, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
  rw [err, le_div_iff₀ Real.two_pi_pos, mul_comm, hnrm]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with u
  rw [← sub_mul, norm_mul, show ‖P u‖ = 1 from wave_norm _, mul_one]

/-- Both lattice estimates in equation (2) with one uniform error function. -/
theorem local_limit : Assembly.LatticeEstimate := by
  let e := fun n => err n 0 + err n (RankTransfer.J n)
  refine ⟨e, ?_, ?_⟩
  · simpa [e] using (err_zero (fun _ => 0) (fun _ => Or.inl rfl)).add
      (err_zero RankTransfer.J (fun _ => Or.inr rfl))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  intro start hs
  refine ⟨weight_integrable hn start, fun a => (error_bound hn start a).trans ?_⟩
  unfold e
  rcases hs with rfl|rfl
  · exact le_add_of_nonneg_right (err_nonneg _ _)
  · exact le_add_of_nonneg_left (err_nonneg _ _)

/-- The actual bin comparison, including tests depending on n. -/
theorem bin_comparison : RankWeak.BinComparison μ E :=
  Assembly.bin_comparison_of_lattice local_limit

/-- The two unconditional marginal laws on uniform partitions.
No input from the Gaussian process or a conditional density estimate is required. -/
theorem ranked_and_vague (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hf : p ≠ ⊤) :
    Targets.RankedLimit p ∧ Targets.PointLimit p hf :=
  Assembly.ranked_and_vague_of_lattice local_limit p hp hf

end Window.Fourier
