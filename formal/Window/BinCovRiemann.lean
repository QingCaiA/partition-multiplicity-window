import Window.BinCovAbsence

/-! Integration against continuous tests supported in the positive half-line. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal Classical
namespace Window.BinCov
open Window.Model Window.Localization Window.Occupancy

open Window.Vague

theorem compact_bounds (f : Test) :
    ∃ B : ℝ, 0 < B ∧ (∀ x, ‖extendZero f x‖ ≤ B) ∧ (∀ x, B < x → extendZero f x = 0) := by
  have hc : IsCompact (tsupport (f : Ray → ℝ)) := f.hasCompactSupport
  obtain ⟨b,hb⟩ := (hc.image (continuous_subtype_val : Continuous (fun x : Ray => x.val))).bddAbove
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (map_continuous f).continuousOn
  let B := max 1 (max b C)
  have h0 : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have h1 : b ≤ B := (le_max_left _ C).trans (le_max_right _ _)
  have h2 : C ≤ B := (le_max_right b _).trans (le_max_right _ _)
  refine ⟨B,h0,?_,?_⟩
  · intro x
    unfold extendZero
    split
    · rename_i hx
      by_cases h : (⟨x,hx⟩:Ray) ∈ tsupport (f : Ray → ℝ)
      · exact (hC _ h).trans h2
      · rw [image_eq_zero_of_nmem_tsupport h,norm_zero]
        exact h0.le
    · rw [norm_zero]; exact h0.le
  · intro x hx
    have hp := h0.trans hx
    rw [extendZero,dif_pos hp]
    apply image_eq_zero_of_nmem_tsupport
    intro h
    exact not_le_of_gt hx ((hb (show x ∈ (fun p : Ray => p.val) '' tsupport (f : Ray → ℝ)
      from ⟨⟨x,hp⟩,h,rfl⟩)).trans h1)

def avg (f : Test) (n : ℕ) (g : ℕ → ℝ) :=
  eps n * ∑ m ∈ Finset.Icc 1 n, extendZero f (eps n * m) * g m

private def grid (f : Test) (n : ℕ) (g : ℕ → ℝ) (j : ℕ) :=
  extendZero f (eps n * ((j+1:ℕ):ℝ)) * g (j+1)

private theorem avg_grid (f : Test) (n : ℕ) (g : ℕ → ℝ) :
    avg f n g = eps n * ∑ j ∈ Finset.range n, grid f n g j := by
  unfold avg
  congr 1
  have h := Finset.sum_Ico_add' (fun m : ℕ => extendZero f (eps n*m)*g m) 0 n 1
  simp only [Nat.Ico_zero_eq_range,zero_add,Nat.Ico_succ_right] at h
  exact h.symm

private def major (B C x : ℝ) := (Icc (0:ℝ) B).indicator (fun _ => B*C) x

private theorem major_int (B C : ℝ) : IntegrableOn (major B C) (Ioi 0) :=
  ((integrable_indicator_iff measurableSet_Icc).mpr
    (continuous_const.integrableOn_Icc (μ := volume))).integrableOn

private theorem major_nn {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (x : ℝ) : 0 ≤ major B C x := by
  rw [major,indicator_apply]; split <;> positivity

private theorem grid_bound (f : Test) {a B C : ℝ} (hB : 0 < B)
    (hf : ∀ x, ‖extendZero f x‖ ≤ B) (hl : ∀ x, x < a → extendZero f x = 0)
    (hu : ∀ x, B < x → extendZero f x = 0)
    (hC : 0 ≤ C) {n : ℕ} (hn : 0 < n) {g : ℕ → ℝ}
    (hg : ∀ m : ℕ, a ≤ eps n * m → ‖g m‖ ≤ C)
    (x : ℝ) (hx : 0 < x) : ‖grid f n g (idx n x)‖ ≤ major B C x := by
  change ‖extendZero f (right n x) * g (bin n x)‖ ≤ _
  by_cases h0 : right n x < a
  · rw [hl _ h0,zero_mul,norm_zero]
    exact major_nn hB hC _
  by_cases h1 : B < x
  · rw [hu _ (h1.trans_le (right_bounds hn hx.le).1),zero_mul,norm_zero]
    exact major_nn hB hC _
  rw [norm_mul,major,Set.indicator_of_mem (show x ∈ Icc (0:ℝ) B from
    ⟨hx.le,not_lt.mp h1⟩)]
  exact mul_le_mul (hf _) (hg _ (le_of_not_gt h0)) (norm_nonneg _) hB.le

theorem avg_limit (f : Test) {g : ℕ → ℕ → ℝ} {G : ℝ → ℝ}
    (hh : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun n => g n (bin n x)) atTop (𝓝 (G x)))
    (hb : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ m : ℕ, a ≤ eps n * m → ‖g n m‖ ≤ C) :
    Tendsto (fun n => avg f n (g n)) atTop
      (𝓝 (∫ x in Ioi (0:ℝ), extendZero f x * G x)) := by
  obtain ⟨a,ha,hl⟩ := vanish_near_zero f
  obtain ⟨B,hB,hf,hu⟩ := compact_bounds f
  obtain ⟨C,hC,hg⟩ := hb a ha
  simp_rw [avg_grid]
  refine grid_limit eps_mul_n (F := fun n => grid f n (g n)) ?_ (major_int B C) ?_
  · filter_upwards [hh,ae_restrict_mem measurableSet_Ioi] with x hx hp
    exact (((continuous_extendZero f).tendsto _).comp (right_lim hp)).mul hx
  · filter_upwards [eventually_gt_atTop (0:ℕ),hg] with n hn he
    exact grid_bound f hB hf hl hu hC hn he

theorem uniform_avg (f : Test) {D : ℕ → ℕ → ℕ → ℝ}
    (hb : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ m l : ℕ, a ≤ eps n * m → a ≤ eps n * l → ‖D n m l‖ ≤ C)
    (a : ℝ) (ha : 0<a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ m : ℕ, a ≤ eps n * m →
      ‖avg f n (D n m)‖ ≤ C := by
  obtain ⟨b,hb',hl⟩ := vanish_near_zero f
  obtain ⟨B,hB,hf,hu⟩ := compact_bounds f
  obtain ⟨C,hC,hg⟩ := hb (min a b) (lt_min ha hb')
  refine ⟨∫ v in Ioi (0:ℝ), major B C v, integral_nonneg (major_nn hB hC), ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),hg] with n hn he
  intro m hm
  rw [avg_grid,← grid_integral hn]
  refine norm_integral_le_of_norm_le (major_int B C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  split
  · exact grid_bound f hB hf hl hu hC hn
      (fun l hbl => he m l ((min_le_left _ _).trans hm) ((min_le_right _ _).trans hbl)) v hv
  · rw [norm_zero]; exact major_nn hB hC _

theorem double_limit (f g : Test) {D : ℕ → ℕ → ℕ → ℝ} {G : ℝ → ℝ → ℝ}
    (hl : ∀ x y : ℝ, 0<x → 0<y → x≠y →
      Tendsto (fun n => D n (bin n x) (bin n y)) atTop (𝓝 (G x y)))
    (hb : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ m l : ℕ,
      a ≤ eps n * m → a ≤ eps n * l → ‖D n m l‖ ≤ C) :
    Tendsto (fun n => avg f n (fun m => avg g n (D n m))) atTop
      (𝓝 (∫ x in Ioi (0:ℝ), extendZero f x *
        (∫ y in Ioi (0:ℝ), extendZero g y * G x y))) := by
  refine avg_limit f ?_ (uniform_avg g hb)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  refine avg_limit g ?_ ?_
  · have hn : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), y ≠ x := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi,hn] with y hy hxy
    exact hl x y hx hy hxy.symm
  · intro a ha
    obtain ⟨C,hC,h⟩ := hb (min a x) (lt_min ha hx)
    refine ⟨C,hC,?_⟩
    filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hp
    exact fun m hm => hn (bin n x) m ((min_le_right _ _).trans
      (right_bounds hp hx.le).1) ((min_le_left _ _).trans hm)

theorem diagonal_average (f g : Test) :
    Tendsto (fun n => avg f n (fun m => extendZero g (eps n*m) * diagonal n m)) atTop
      (𝓝 (∫ x in Ioi (0:ℝ), extendZero f x * extendZero g x *
        (Real.exp (-1/x^2) - Real.exp (-2/x^2)))) := by
  simp_rw [mul_assoc (extendZero f _)]
  refine avg_limit f ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (((continuous_extendZero g).tendsto _).comp (right_lim hx)).mul (diagonal_lim hx)
  · intro a _
    obtain ⟨B,hB,hg,_⟩ := compact_bounds g
    refine ⟨B,hB.le,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    intro m _
    obtain ⟨h₁,h₂⟩ := Q_bounds hn m
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hg _)
    rw [Real.norm_eq_abs,abs_le,diagonal]
    constructor <;> nlinarith

theorem off_average (f g : Test) :
    Tendsto (fun n => avg f n (fun m => avg g n (off n m))) atTop
      (𝓝 (2 * ∫ x in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ),
        extendZero f x * extendZero g y * Real.exp (-1/x^2 - 1/y^2) / (x+y)^3)) := by
  have h : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ m l : ℕ,
      a ≤ eps n * m → a ≤ eps n * l → ‖off n m l‖ ≤ C := by
    intro a ha
    refine ⟨4 * ((1/a^2)/a), by positivity, ?_⟩
    simp only [Real.norm_eq_abs]
    exact off_bound ha
  have ht := double_limit f g (D := off) (G := fun x y =>
    Real.exp (-1/x^2 - 1/y^2) * (2/(x+y)^3)) (fun _ _ hx hy => off_lim hx hy) h
  convert ht using 2
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by ring

end Window.BinCov
