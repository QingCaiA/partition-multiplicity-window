import Window.PredictableBase
import Window.CentralRow
import Window.FourierProduct

/-! Conditional cancellation for a categorical martingale.
Predictability is expressed by dependence on the preceding rows. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Classical
namespace Window.Martingale
open Deletion Localization Predictable Fourier
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M : ℕ → Ω → ℕ} {s : Finset ℕ} {t : ℝ} {j : ℕ}
  {A : ℕ → ℕ → Ω → ℝ}

def center (t : ℝ) (s : Finset ℕ) (A : ℕ → ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) :=
  ∑ m ∈ s, A j m ω * mass t j m

def adjusted (t : ℝ) (s : Finset ℕ) (A : ℕ → ℕ → Ω → ℝ) (j m : ℕ) (ω : Ω) :=
  (A j m ω)^2 - 2 * center t s A j ω * A j m ω

omit [MeasurableSpace Ω] in
theorem square_identity (M : ℕ → Ω → ℕ) (s : Finset ℕ) (t : ℝ)
    (A : ℕ → ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) :
    jump M t j s (A j) ω ^ 2 - rowVar M t s A j ω =
      jump M t j s (adjusted t s A j) ω := by
  let U := ∑ m ∈ s, A j m ω * Deletion.hit M j m ω
  let Z := center t s A j ω
  have hj : jump M t j s (A j) ω = U-Z := by
    simp only [jump,mul_sub,Finset.sum_sub_distrib]; rfl
  have he : U^2 = ∑ m ∈ s, (A j m ω)^2 * Deletion.hit M j m ω := by
    simp only [U, Deletion.hit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split <;> simp
  let T := ∑ m ∈ s, (A j m ω)^2 * mass t j m
  have hb : jump M t j s (adjusted t s A j) ω =
      U^2 - T - 2*Z*jump M t j s (A j) ω := by
    rw [he]
    unfold T jump
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    unfold adjusted Z
    ring
  rw [hb,hj]
  change (U-Z)^2 - (T-Z^2) = _
  ring

omit [MeasurableSpace Ω] in
theorem adj_past (t : ℝ) (ha : ∀ m ∈ s, Past M j (A j m)) :
    ∀ m ∈ s, Past M j (adjusted t s A j m) := by
  have hz : Past M j (center t s A j) := Past.sum
    (A := fun m ω => A j m ω * mass t j m) (fun m hm => (ha m hm).mul (Past.const _))
  exact fun m hm => (ha m hm).sq.sub (((Past.const _).mul hz).mul (ha m hm))

theorem complex_zero (h : GeometricRows μ M t) {B : ℕ → Ω → ℝ}
    (hb : ∀ m ∈ s, Past M j (B m)) {f : Ω → ℂ}
    (hr : Past M j (fun ω => (f ω).re)) (hi : Past M j (fun ω => (f ω).im)) :
    Integrable (fun ω => f ω * (jump M t j s B ω : ℂ)) μ ∧
    (∫ ω, f ω * (jump M t j s B ω : ℂ) ∂μ) = 0 := by
  let d := jump M t j s B
  have hd : Past M (j+1) d := jump_past t hb
  have hR : Integrable (fun ω => (f ω).re * d ω) μ :=
    ((hr.mono (Nat.le_succ j)).mul hd).int h
  have hI : Integrable (fun ω => (f ω).im * d ω) μ :=
    ((hi.mono (Nat.le_succ j)).mul hd).int h
  have he : (fun ω => f ω * (jump M t j s B ω : ℂ)) =
      fun ω => (((f ω).re * d ω : ℝ) : ℂ) + (((f ω).im * d ω : ℝ) : ℂ) * Complex.I := by
    funext ω
    change f ω * (d ω : ℂ) = _
    apply Complex.ext <;> simp
  rw [he]
  have hr' : Integrable (fun ω => (((f ω).re * d ω : ℝ) : ℂ)) μ := hR.ofReal
  have hi' : Integrable (fun ω => (((f ω).im * d ω : ℝ) : ℂ) * Complex.I) μ :=
    hI.ofReal.mul_const Complex.I
  refine ⟨hR.ofReal.add hi', ?_⟩
  rw [integral_add hr' hi', integral_mul_const]
  have rr (g : Ω → ℝ) : (∫ ω, (g ω : ℂ) ∂μ) = ((∫ ω, g ω ∂μ : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [rr,rr]
  have h1 : (∫ ω, (f ω).re * d ω ∂μ) = 0 := jump_orthogonal h hr hb
  have h2 : (∫ ω, (f ω).im * d ω ∂μ) = 0 := jump_orthogonal h hi hb
  rw [h1,h2]; simp

def phase (x v : ℝ) : ℂ := (Real.exp (v/2) : ℂ) * wave x

@[simp] theorem phase_norm (x v : ℝ) : ‖phase x v‖ = Real.exp (v/2) := by
  rw [phase, norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem local_error {δ x y : ℝ} (hd : 0 ≤ δ) (h1 : δ ≤ 1) (hx : |x| ≤ δ)
    (hy : 0 ≤ y) (hb : y ≤ δ^2) :
    ‖wave x - (Real.exp (-y/2) : ℂ) -
      ((x:ℂ) * Complex.I - ((x^2-y:ℝ) : ℂ)/2)‖ ≤ 4*δ*x^2 + δ*y := by
  have hxy : y ≤ δ := hb.trans (by nlinarith)
  have ht : ‖((-y/2:ℝ):ℂ)‖ = y/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hq := Complex.norm_exp_sub_one_sub_id_le
    (show ‖((-y/2:ℝ):ℂ)‖ ≤ 1 by rw [ht]; linarith)
  rw [ht, ← Complex.ofReal_exp] at hq
  have hx' := Central.imaginary_cubic x
  change ‖wave x - 1 - x * Complex.I + (x:ℂ)^2/2‖ ≤ _ at hx'
  have eq : wave x - (Real.exp (-y/2) : ℂ) -
      ((x:ℂ)*Complex.I - ((x^2-y:ℝ):ℂ)/2) =
      (wave x - 1 - x*Complex.I + (x:ℂ)^2/2) -
      ((Real.exp (-y/2) : ℂ) - 1 - ((-y/2:ℝ):ℂ)) := by push_cast; ring
  rw [eq]
  refine (norm_sub_le _ _).trans ((add_le_add hx' hq).trans (add_le_add ?_ ?_))
  · rw [pow_succ, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]
  · nlinarith

theorem step_error {δ x y B : ℝ} (a v : ℝ) (hd : 0 ≤ δ) (h1 : δ ≤ 1) (hx : |x| ≤ δ)
    (hy : 0 ≤ y) (hb : y ≤ δ^2) (ht : v+y ≤ B) :
    ‖phase (a+x) (v+y) - phase a v -
      (phase a (v+y) * x * Complex.I - phase a (v+y) * ((x^2-y:ℝ):ℂ)/2)‖ ≤
      Real.exp (B/2) * (4*δ*x^2 + δ*y) := by
  have h : phase a (v+y) * (Real.exp (-y/2):ℂ) = phase a v := by
    unfold phase
    rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add, show (v+y)/2 + -y/2 = v/2 by ring]
  have h' : phase (a+x) (v+y) = phase a (v+y) * wave x := by
    rw [phase,phase,wave_add,mul_assoc]
  rw [h',← h, show ∀ z : ℂ, z * x * Complex.I - z * ((x^2-y:ℝ):ℂ)/2 =
    z * ((x:ℂ)*Complex.I - ((x^2-y:ℝ):ℂ)/2) from fun z => by ring,
    ← mul_sub, ← mul_sub, norm_mul, phase_norm]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith))
    (local_error hd h1 hx hy hb) (norm_nonneg _) (Real.exp_pos _).le

omit [MeasurableSpace Ω] in
theorem phase_past {u v : Ω → ℝ} (hu : Past M j u) (hv : Past M j v) :
    Past M j (fun ω => (phase (u ω) (v ω)).re) ∧
    Past M j (fun ω => (phase (u ω) (v ω)).im) := by
  obtain ⟨C,hC⟩ := hv.bdd
  have he (ω : Ω) : ‖phase (u ω) (v ω)‖ ≤ Real.exp (C/2) := by
    rw [phase_norm,Real.exp_le_exp]
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hC ω)) (by norm_num)
  refine ⟨⟨?_,Real.exp (C/2),fun ω => (Complex.abs_re_le_norm _).trans (he ω)⟩,
    ⟨?_,Real.exp (C/2),fun ω => (Complex.abs_im_le_norm _).trans (he ω)⟩⟩ <;>
    intro ω η h <;> rw [hu.same ω η h, hv.same ω η h]

theorem phase_int (h : GeometricRows μ M t) {u v : Ω → ℝ} (hu : Past M j u)
    (hv : Past M j v) : Integrable (fun ω => phase (u ω) (v ω)) μ := by
  obtain ⟨C,hC⟩ := hv.bdd
  refine (integrable_const (Real.exp (C/2))).mono' ?_ ?_
  · have hm := hu.meas h
    have hn := hv.meas h
    exact ((Complex.continuous_ofReal.measurable.comp (hn.div_const 2).exp).mul
      (wave_continuous.measurable.comp hm)).aestronglyMeasurable
  · filter_upwards with ω
    rw [phase_norm,Real.exp_le_exp]
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hC ω)) (by norm_num)

end Window.Martingale
