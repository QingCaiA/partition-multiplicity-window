import Window.LocalData

/-!
Reduction of the likelihood estimate to the two uniform lattice estimates
in (2) and the small displacement of their centers. These are specified
separately. Neither the local limit theorem nor a bound on the conditioning
probability is silently built into the distribution of the rows.
-/
noncomputable section
open Filter MeasureTheory Real
open scoped Topology
namespace Window.Local
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : ℕ → Ω → ℝ}

def scale (n : ℕ) := Model.eps n ^ 3
def V := Real.pi ^ 2 / 3
def height := 1 / Real.sqrt (2 * Real.pi * V)

theorem height_pos : 0 < height := by unfold height V; positivity

def weight (E : ℕ → Ω → ℝ) (n start : ℕ) (ω : Ω) : ℝ :=
  ∑' i : ℕ, if i < start then 0 else ((i+1:ℕ) : ℝ) * rows E n i ω

def distance (μ : Measure Ω) (E : ℕ → Ω → ℝ) (n start : ℕ) (a : ℤ) : ℝ :=
  scale n * ((a : ℝ) - ∫ ω, weight E n start ω ∂μ) / Real.sqrt V

def shifted (μ : Measure Ω) (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  distance μ E n (RankTransfer.J n) (n - (frontSum E n ω : ℤ))

/-- (2) for the full sum and the sum after the prescribed cutoff, at every
integer, with a single uniform error going to zero. Proved in Window.Lattice for the explicit product measure. -/
def LocalLimit (μ : Measure Ω) (E : ℕ → Ω → ℝ) : Prop :=
  ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ start : ℕ, start = 0 ∨ start = RankTransfer.J n →
      Integrable (weight E n start) μ ∧
      ∀ a : ℤ, |μ.real (event E n start a) / scale n -
        height * exp (-(distance μ E n start a)^2 / 2)| ≤ err n

/-- Remaining mean and early-row displacement estimates for use with (2). -/
def SmallShift (μ : Measure Ω) (E : ℕ → Ω → ℝ) : Prop :=
  Tendsto (fun n => distance μ E n 0 (n:ℤ)) atTop (𝓝 0) ∧
  (∀ n, Integrable (fun ω => (shifted μ E n ω)^2) μ) ∧
  Tendsto (fun n => ∫ ω, (shifted μ E n ω)^2 ∂μ) atTop (𝓝 0)

def mass (μ : Measure Ω) (E : ℕ → Ω → ℝ) (n : ℕ) :=
  μ.real (Conditioning.sizeEvent (Model.t n) (fun j ω => RankTransfer.row E ω j) n)

omit [MeasurableSpace Ω] in
theorem event_zero (E : ℕ → Ω → ℝ) (n : ℕ) :
    event E n 0 n = Conditioning.sizeEvent (Model.t n) (fun j ω => RankTransfer.row E ω j) n := by
  ext ω
  rw [Conditioning.sizeEvent_iff]
  simp only [event, rows, Set.mem_setOf_eq, ← Finset.range_eq_Ico, Nat.cast_inj]

omit [IsProbabilityMeasure μ] in
theorem peak (h : LocalLimit μ E) (hs : SmallShift μ E) :
    Tendsto (fun n => mass μ E n / scale n) atTop (𝓝 height) := by
  obtain ⟨err,he,hb⟩ := h
  let y := fun n : ℕ => height * exp (-(distance μ E n 0 n)^2 / 2)
  have hy : Tendsto y atTop (𝓝 height) := by
    simpa [y, Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp ((hs.1.pow 2).neg.div_const 2)).const_mul height
  have hz : ∀ᶠ n in atTop, |mass μ E n / scale n - y n| ≤ err n := by
    filter_upwards [hb] with n hn
    have e := (hn 0 (Or.inl rfl)).2 n
    rw [event_zero] at e
    exact e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n => y n - err n) atTop (𝓝 height) by simpa using hy.sub he)
    (show Tendsto (fun n => y n + err n) atTop (𝓝 height) by simpa using hy.add he) ?_ ?_
  · filter_upwards [hz] with n h
    linarith [(abs_le.mp h).1]
  · filter_upwards [hz] with n h
    linarith [(abs_le.mp h).2]

omit [IsProbabilityMeasure μ] in
theorem mass_lower (h : LocalLimit μ E) (hs : SmallShift μ E) :
    ∀ᶠ n in atTop, Model.t n ^ 3 ≤ mass μ E n := by
  have hz : Tendsto scale atTop (𝓝 0) := by
    simpa [scale, Model.eps] using (Real.continuous_sqrt.continuousAt.tendsto.comp
      RankTransfer.mesh_zero).pow 3
  filter_upwards [eventually_gt_atTop 0, (peak h hs).eventually
    (le_mem_nhds (half_lt_self height_pos)), hz.eventually
    (ge_mem_nhds (half_pos height_pos))] with n hn h1 h2
  have ht := Model.t_pos hn
  have hm : 0 < scale n := by unfold scale Model.eps; positivity
  have h3 := (le_div_iff₀ hm).mp (le_trans h2 h1)
  have hid : scale n * scale n = Model.t n ^ 3 := by
    rw [scale, ← mul_pow, Model.eps, Real.mul_self_sqrt ht.le]
  rwa [hid] at h3

def numerator (μ : Measure Ω) (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  μ.real (event E n (RankTransfer.J n) ((n:ℤ) - frontSum E n ω)) / scale n

omit [IsProbabilityMeasure μ] in
theorem numerator_meas (hE : RankWeak.UnitRows μ E) (n : ℕ) :
    Measurable (numerator μ E n) := by
  have hm : Measurable (frontSum E n) :=
    Finset.measurable_sum _ (fun j _ =>
      (Conditioning.row_measurable hE.scaled (Model.t n) j).const_mul _)
  exact (measurable_of_countable (fun k : ℕ =>
    μ.real (event E n (RankTransfer.J n) ((n:ℤ) - k)) / scale n)).comp hm

theorem likelihood_convergence (hE : RankWeak.UnitRows μ E)
    (h : LocalLimit μ E) (hs : SmallShift μ E) :
    (∀ᶠ n in atTop, MemLp (fun ω => ratio μ E n ω - 1) 2 μ) ∧
    Tendsto (fun n => ∫ ω, (ratio μ E n ω - 1)^2 ∂μ) atTop (𝓝 0) := by
  have ht := peak h hs
  obtain ⟨err,he,hb⟩ := h
  have hu : ∀ᶠ n in atTop, ∀ ω, |numerator μ E n ω -
      height * exp (-(shifted μ E n ω)^2/2)| ≤ err n := by
    filter_upwards [hb] with n hn
    exact fun ω => (hn _ (Or.inr rfl)).2 _
  have hm := numerator_meas hE
  obtain ⟨hi,hl⟩ := Likelihood.ratio_L2 height_pos ht he hm hs.2.1 hs.2.2 hu
  have hid : ∀ᶠ n in atTop, (fun ω => numerator μ E n ω / (mass μ E n / scale n)) =
      ratio μ E n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have ht := Model.t_pos hn
    have hh : 0 < scale n := by unfold scale Model.eps; positivity
    funext ω
    unfold numerator mass ratio
    rw [div_div_div_cancel_right₀ hh.ne']
  constructor
  · filter_upwards [hi,hid] with n hin hn
    rw [← hn]
    exact (memLp_two_iff_integrable_sq
      (((hm n).div_const _).sub measurable_const).aestronglyMeasurable).mpr hin
  · refine hl.congr' ?_
    filter_upwards [hid] with n hn
    rw [← hn]

end Window.Local
