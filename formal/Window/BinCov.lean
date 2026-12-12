import Window.BinCovRiemann

/-! Covariance convergence for the actual prefix occupancy indicators. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal Classical
namespace Window.BinCov
open Window.Model Window.Localization Window.Occupancy

open Window.Vague

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : ℕ → Ω → ℝ}

def present (E : ℕ → Ω → ℝ) (n m : ℕ) :=
  hit (Local.rows E n) (RankTransfer.J n) m

def entry (μ : Measure Ω) (E : ℕ → Ω → ℝ) (n m l : ℕ) :=
  μ.real (present E n m ∩ present E n l) - μ.real (present E n m) * μ.real (present E n l)

private theorem absent_prob (hE : RankWeak.UnitRows μ E) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    μ.real (present E n m)ᶜ = Q n m := by
  have hh : GeometricRows μ (Local.rows E n) (t n) := rows_of_exponentials hE.scaled (t_pos hn)
  have hi := hh.indep.meas_biInter (S := Finset.range (RankTransfer.J n))
    (s := fun j => {ω | Local.rows E n j ω = m}ᶜ)
    (fun j _ => MeasurableSet.compl ⟨{m},measurableSet_singleton m,rfl⟩)
  rw [present,hit,compl_compl,missing,measureReal_def,hi,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  change μ.real {ω | Local.rows E n j ω = m}ᶜ = 1 - p n j m
  have hm : MeasurableSet {ω | Local.rows E n j ω = m} := hh.meas j (measurableSet_singleton m)
  rw [measureReal_compl hm,measureReal_univ_eq_one,hh.prob]
  rfl

private theorem absent_pair (hE : RankWeak.UnitRows μ E) {n : ℕ} (hn : 0 < n)
    {m l : ℕ} (hne : m≠l) :
    μ.real (present E n m ∪ present E n l)ᶜ = Q₂ n m l := by
  have hh : GeometricRows μ (Local.rows E n) (t n) := rows_of_exponentials hE.scaled (t_pos hn)
  let A := fun j k => {ω | Local.rows E n j ω = k}
  have he : (present E n m ∪ present E n l)ᶜ =
      ⋂ j ∈ Finset.range (RankTransfer.J n), (A j m ∪ A j l)ᶜ := by
    simp only [present,hit,missing,compl_union,compl_compl,iInter_inter_distrib]
    rfl
  have hi := hh.indep.meas_biInter (S := Finset.range (RankTransfer.J n))
    (s := fun j => (A j m ∪ A j l)ᶜ)
    (fun j _ => MeasurableSet.compl (MeasurableSet.union
      ⟨{m},measurableSet_singleton m,rfl⟩ ⟨{l},measurableSet_singleton l,rfl⟩))
  rw [he,measureReal_def,hi,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  change μ.real (A j m ∪ A j l)ᶜ = 1-p n j m-p n j l
  have hm (k) : MeasurableSet (A j k) := hh.meas j (measurableSet_singleton k)
  have hd : Disjoint (A j m) (A j l) :=
    Set.disjoint_left.mpr fun _ hm hl => hne ((Eq.symm hm).trans hl)
  rw [measureReal_compl ((hm m).union (hm l)),measureReal_univ_eq_one,
    measureReal_union hd (hm l),← sub_sub]
  unfold A p
  rw [hh.prob,hh.prob]

theorem entry_eq (hE : RankWeak.UnitRows μ E) {n : ℕ} (hn : 0 < n) (m l : ℕ) :
    entry μ E n m l = (if m=l then diagonal n m else 0) - eps n * off n m l := by
  have hh : GeometricRows μ (Local.rows E n) (t n) := rows_of_exponentials hE.scaled (t_pos hn)
  have hm (k) : MeasurableSet (present E n k) := hit_meas hh _ _
  have ha (k) := absent_prob hE hn k
  simp only [measureReal_compl (hm _),measureReal_univ_eq_one] at ha
  rw [entry,off]
  by_cases he : m=l
  · subst l
    rw [if_pos rfl,if_pos rfl,inter_self,diagonal,← ha]
    ring
  · have hb := absent_pair hE hn he
    rw [measureReal_compl ((hm m).union (hm l)),measureReal_univ_eq_one] at hb
    have hi := measureReal_union_add_inter (μ := μ) (s := present E n m) (hm l)
    rw [if_neg he,if_neg he,mul_div_cancel₀ _ (eps_pos hn).ne',← ha,← ha,← hb]
    linarith

def form (μ : Measure Ω) (E : ℕ → Ω → ℝ) (f g : Test) (n : ℕ) :=
  eps n * ∑ m ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n,
    extendZero f (eps n*m) * extendZero g (eps n*l) * entry μ E n m l

theorem form_eq (hE : RankWeak.UnitRows μ E) {n : ℕ} (hn : 0 < n) (f g : Test) :
    form μ E f g n =
      avg f n (fun m => extendZero g (eps n*m) * diagonal n m) -
      avg f n (fun m => avg g n (off n m)) := by
  unfold form avg
  rw [← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  simp_rw [entry_eq hE hn,mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [mul_ite,mul_zero,Finset.sum_ite_eq,if_pos hm]
    ring
  · rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring

/-- Equation (8) for the actual centered occupancy covariance form. -/
theorem covariance_limit (hE : RankWeak.UnitRows μ E) (f g : Test) :
    Tendsto (form μ E f g) atTop (𝓝 (Targets.kernel f g)) := by
  refine ((diagonal_average f g).sub (off_average f g)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (form_eq hE hn f g).symm

end Window.BinCov
