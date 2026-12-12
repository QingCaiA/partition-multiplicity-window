import Window.Martingale

/-! Exponential compensation of a finite categorical martingale. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical
namespace Window.Martingale
open Deletion Localization Predictable Fourier
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M : ℕ → Ω → ℕ} {s : Finset ℕ} {t : ℝ} {j J : ℕ}
  {A : ℕ → ℕ → Ω → ℝ} {B δ : ℝ}

def averagePhase (g : Ω → ℝ) (μ : Measure Ω) (M : ℕ → Ω → ℕ) (t : ℝ) (s : Finset ℕ)
    (A : ℕ → ℕ → Ω → ℝ) (j : ℕ) :=
  ∫ ω, phase (g ω + mart M t s A j ω) (total M t s A j ω) ∂μ

omit [MeasurableSpace Ω] in
theorem total_succ (M : ℕ → Ω → ℕ) (t : ℝ) (s : Finset ℕ)
    (A : ℕ → ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) :
    total M t s A (j+1) ω = total M t s A j ω + rowVar M t s A j ω :=
  Finset.sum_range_succ _ _

theorem one_step {g : Ω → ℝ} (hg : Past M j g) (h : GeometricRows μ M t)
    (ha : ∀ j, ∀ m ∈ s, Past M j (A j m)) (hd : 0 ≤ δ) (h1 : δ ≤ 1)
    (hx : ∀ ω, |jump M t j s (A j) ω| ≤ δ)
    (hy : ∀ ω, rowVar M t s A j ω ≤ δ^2)
    (ht : ∀ ω, total M t s A (j+1) ω ≤ B) :
    ‖averagePhase g μ M t s A (j+1) - averagePhase g μ M t s A j‖ ≤
       (Real.exp (B/2) * (5*δ)) * ∫ ω, rowVar M t s A j ω ∂μ := by
  let a := fun ω => g ω + mart M t s A j ω
  let v := total M t s A j
  let x := jump M t j s (A j)
  let y := rowVar M t s A j
  let f := fun ω => phase (a ω) (v ω + y ω)
  have h₁ : Past M j a := hg.add (mart_past t ha j)
  have h₂ : Past M j v := total_past ha j
  have h₃ : Past M j y := rowVar_past ha j
  have h₄ : Past M (j+1) x := jump_past t (ha j)
  obtain ⟨hr,hi⟩ := phase_past h₁ (h₂.add h₃)
  obtain ⟨iu, eu⟩ := complex_zero (f := f) h (ha j) hr hi
  obtain ⟨iw, ew⟩ := complex_zero (f := f) h (adj_past t (ha j)) hr hi
  simp_rw [← square_identity] at iw ew
  let D := fun ω => phase (a ω+x ω) (v ω+y ω) - phase (a ω) (v ω)
  let Q := fun ω => f ω * (x ω:ℂ) * Complex.I - f ω * ((x ω^2-y ω:ℝ):ℂ)/2
  have i1 : Integrable (fun ω => phase (a ω+x ω) (v ω+y ω)) μ :=
    phase_int h ((h₁.mono (Nat.le_succ j)).add h₄) ((h₂.add h₃).mono (Nat.le_succ j))
  have i0 := phase_int h h₁ h₂
  have iD : Integrable D μ := i1.sub i0
  have iQ : Integrable Q μ := (iu.mul_const _).sub (iw.div_const _)
  have eQ : (∫ ω, Q ω ∂μ) = 0 := by
    unfold Q x y
    rw [integral_sub (iu.mul_const _) (iw.div_const _), integral_mul_const, integral_div,
      eu, ew]
    simp
  have em : averagePhase g μ M t s A (j+1) - averagePhase g μ M t s A j =
      ∫ ω, D ω - Q ω ∂μ := by
    rw [integral_sub iD iQ, eQ, sub_zero]
    unfold D
    rw [integral_sub i1 i0]
    have hk (ω : Ω) : g ω + mart M t s A (j+1) ω = a ω + x ω := by
      unfold a x mart
      rw [Finset.sum_range_succ,add_assoc]
    simp only [averagePhase,hk,total_succ,a,x,v,y]
  let G := fun ω => Real.exp (B/2) * (4*δ*x ω^2 + δ*y ω)
  have ix := h₄.sq.int h
  have iy := h₃.int h
  have ig : Integrable G μ :=
    ((ix.const_mul (4*δ)).add (iy.const_mul δ)).const_mul _
  rw [em]
  refine (norm_integral_le_of_norm_le ig (f := fun ω => D ω - Q ω)
    (Eventually.of_forall fun ω => ?_)).trans ?_
  · exact step_error (a ω) (v ω) hd h1 (hx ω) (rowVar_nonneg h s A j ω) (hy ω)
      ((total_succ M t s A j ω).symm.trans_le (ht ω))
  · have he : (∫ ω, x ω^2 ∂μ) = ∫ ω, y ω ∂μ := step_mean h ha j
    unfold G
    rw [integral_const_mul, integral_add (ix.const_mul _) (iy.const_mul _),
      integral_const_mul, integral_const_mul, he]
    unfold y
    exact le_of_eq (by ring)

theorem compensated {g : Ω → ℝ} {k : ℕ} (hg : Past M k g) (hk : k ≤ J)
    (h : GeometricRows μ M t)
    (ha : ∀ j, ∀ m ∈ s, Past M j (A j m)) (hd : 0 ≤ δ) (h1 : δ ≤ 1)
    (ht : ∀ ω, total M t s A J ω ≤ B)
    (hx : ∀ j < J, ∀ ω, |jump M t j s (A j) ω| ≤ δ)
    (hy : ∀ j < J, ∀ ω, rowVar M t s A j ω ≤ δ^2) :
    ‖averagePhase g μ M t s A J - averagePhase g μ M t s A k‖ ≤
      (Real.exp (B/2) * (5*δ)) * B := by
  let D := averagePhase g μ M t s A
  have he : averagePhase g μ M t s A J - averagePhase g μ M t s A k =
      ∑ j ∈ Finset.Ico k J, (D (j+1) - D j) := by
    rw [Finset.sum_Ico_eq_sub _ hk, Finset.sum_range_sub, Finset.sum_range_sub]
    unfold D
    abel
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have hi (j : ℕ) : Integrable (rowVar M t s A j) μ := (rowVar_past ha j).int h
  calc
    _ ≤ ∑ j ∈ Finset.Ico k J, (Real.exp (B/2) * (5*δ)) *
        ∫ ω, rowVar M t s A j ω ∂μ := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := (Finset.mem_Ico.mp hj).2
      apply one_step (hg.mono (Finset.mem_Ico.mp hj).1) h ha hd h1 (hx j hj') (hy j hj')
      intro ω
      refine le_trans ?_ (ht ω)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj')
        (fun i _ _ => rowVar_nonneg h s A i ω)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (show Finset.Ico k J ⊆ Finset.range J from fun _ hj =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
        (fun i _ _ => integral_nonneg (rowVar_nonneg h s A i))).trans ?_
      rw [← integral_finset_sum _ (fun j _ => hi j)]
      simpa using integral_mono ((total_past ha J).int h) (integrable_const B) ht

end Window.Martingale
