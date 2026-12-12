import Window.Occupancy

/-! An entire-valued measurable realization of the difference in (4).
Only countably many coordinates of the sample are used. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Window.Derivatives Classical Topology
namespace Window.ErrorField
open Model Estimates Derivatives

abbrev Coeff := (ℕ → ℂ) × (ℕ → ℂ)

def eval (n : ℕ) (c : Coeff) (z : ℂ) :=
  (Real.sqrt (t n / H n) : ℂ) *
    (∑ m ∈ Finset.Icc 1 n, c.1 m * Complex.exp (Complex.log (m:ℂ) * exponent n z)) -
  (1 / Real.sqrt (H n) : ℂ) * ∑ j ∈ Finset.range ⌊1 / eps n⌋₊,
    Complex.exp (z * ((1 - Real.log ((j:ℝ)+1) / H n : ℝ) : ℂ)) /
      (Real.sqrt ((j:ℝ)+1) : ℂ) * c.2 j

theorem eval_entire (n : ℕ) (c : Coeff) : Differentiable ℂ (eval n c) := by
  unfold eval exponent
  apply Differentiable.sub
  · apply Differentiable.const_mul
    refine Differentiable.sum fun m _ => ?_
    exact (Complex.differentiable_exp.comp
      (((differentiable_const _).add (differentiable_id.div_const _)).const_mul _)).const_mul _
  · apply Differentiable.const_mul
    refine Differentiable.sum fun j _ => ?_
    exact ((Complex.differentiable_exp.comp (differentiable_id.mul_const _)).div_const _).mul_const _

def fn (n : ℕ) (c : Coeff) : Entire :=
  ⟨⟨eval n c,(eval_entire n c).continuous⟩,eval_entire n c⟩

theorem fn_cont (n : ℕ) : Continuous (fn n) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun w : Coeff × ℂ => eval n w.1 w.2)
  unfold eval exponent
  fun_prop

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : ℕ → Ω → ℝ}

def coeff (μ : Measure Ω) (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Coeff :=
  (fun m => (Occupancy.hit (Local.rows E n) (RankTransfer.J n) m).indicator
    (fun _ => (1:ℂ)) ω -
    (μ.real (Occupancy.hit (Local.rows E n) (RankTransfer.J n) m) : ℂ),
   fun j => ((Real.sqrt (E j ω) - Real.sqrt Real.pi / 2 : ℝ) : ℂ))

theorem field_meas (hE : RankWeak.UnitRows μ E) {n : ℕ} (hn : 0 < n) :
    Measurable (fun ω => fn n (coeff μ E n ω)) := by
  apply (fn_cont n).measurable.comp
  have hg := Localization.rows_of_exponentials hE.scaled (t_pos hn)
  refine Measurable.prodMk (measurable_pi_lambda _ fun m => ?_)
    (measurable_pi_lambda _ fun j => ?_)
  · exact (measurable_const.indicator (Occupancy.hit_meas hg _ m)).sub measurable_const
  · exact Complex.continuous_ofReal.measurable.comp ((hE.meas j).sqrt.sub_const _)

theorem field_eval (hE : RankWeak.UnitRows μ E) {n : ℕ} (hn : 0 < n) (ω : Ω) (z : ℂ) :
    (fn n (coeff μ E n ω)).val z = F μ E n ω z - P E n ω z := by
  change eval n (coeff μ E n ω) z = _
  have hg := Localization.rows_of_exponentials hE.scaled (t_pos hn)
  let S := fun m => Occupancy.hit (Local.rows E n) (RankTransfer.J n) m
  let w := fun m : ℕ => (m:ℂ)^exponent n z
  have hm (m) : MeasurableSet (S m) := Occupancy.hit_meas hg _ m
  have hi (m) : Integrable ((S m).indicator (fun _ => w m)) μ :=
    (integrable_const _).indicator (hm m)
  unfold eval F P
  congr 2
  rw [Occupancy.distinctSum_eq]
  unfold Occupancy.weightedC
  rw [integral_finset_sum _ (fun m _ => hi m), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm' => ?_
  have hmp : 0 < m := (Finset.mem_Icc.mp hm').1
  change ((S m).indicator (fun _ => (1:ℂ)) ω - μ.real (S m)) *
      Complex.exp (Complex.log (m:ℂ) * exponent n z) =
    (S m).indicator (fun _ => w m) ω - ∫ a, (S m).indicator (fun _ => w m) a ∂μ
  rw [integral_indicator_const _ (hm m), Complex.real_smul, ← Complex.cpow_def_of_ne_zero
    (by exact_mod_cast hmp.ne' : (m:ℂ) ≠ 0)]
  by_cases h : ω ∈ S m <;> simp [h, w, sub_mul]

theorem sup_eq (hE : RankWeak.UnitRows μ E) {n : ℕ} (hn : 0 < n)
    {R : ℝ} (hR : 0 ≤ R) (ω : Ω) :
    BddAbove (errorSet μ E n R ω) ∧
      sSup (errorSet μ E n R ω) = Disk.diskNorm R (fn n (coeff μ E n ω)) ^ 2 := by
  let f := fn n (coeff μ E n ω)
  have hmax : IsGreatest (errorSet μ E n R ω) (Disk.diskNorm R f ^ 2) := by
    obtain ⟨z,hz,h⟩ := Disk.diskNorm_eq_max hR f
    refine ⟨⟨z,hz,?_⟩,?_⟩
    · rw [h]; simp only [f,field_eval hE hn]
    · rintro _ ⟨w,hw,rfl⟩
      letI : CompactSpace (↥(closedBall (0 : ℂ) R)) := isCompact_iff_compactSpace.mp
        (isCompact_closedBall _ _)
      change ‖F μ E n ω w - P E n ω w‖ ^ 2 ≤ _
      rw [← field_eval hE hn]
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm
        (f.val.restrict (closedBall (0:ℂ) R)) ⟨w,hw⟩) 2
  exact ⟨hmax.bddAbove,hmax.csSup_eq⟩

end Window.ErrorField
