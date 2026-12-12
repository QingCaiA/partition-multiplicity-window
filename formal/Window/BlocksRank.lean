import Window.BlocksData

/-!
The two phases are bounded functions of disjoint sets of the revealed
geometric rows. Their independence is exact at every mesh.
-/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Classical
namespace Window.Blocks
open Window.Model Window.UnitModel Window.Deletion Window.Fourier

variable {r D : ℕ}

theorem rank_same (n l : ℕ) (ω η : ℕ → ℝ)
    (he : ∀ i < l, Local.rows E n i ω = Local.rows E n i η) :
    rankValue n l ω = rankValue n l η := by
  unfold rankValue
  apply congrArg Vague.sorted
  funext i
  have eq (m : ℕ) (hm : m < l) :
      Vague.rounded (t n) (RankTransfer.row E ω m) =
        Vague.rounded (t n) (RankTransfer.row E η m) := by
    change (Local.rows E n m ω : ℝ) * t n = (Local.rows E n m η : ℝ) * t n
    rw [he m hm]
  by_cases hi : i < l
  · have heq :
        (∀ j ∈ Finset.range i, Vague.rounded (t n) (RankTransfer.row E ω j) ≠
          Vague.rounded (t n) (RankTransfer.row E ω i)) ↔
        (∀ j ∈ Finset.range i, Vague.rounded (t n) (RankTransfer.row E η j) ≠
          Vague.rounded (t n) (RankTransfer.row E η i)) := by
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      rw [eq j ((Finset.mem_range.mp hj).trans hi), eq i hi]
    simp only [Vague.distinctRow,heq]
    rw [eq i hi]
  · simp [Vague.distinctRow,hi]

theorem rankPhase_past (b : Fin r → ℝ) (n l : ℕ) :
    Past (Local.rows E n) l (rankPhase b n l) := by
  refine ⟨fun ω η he => ?_, ⟨Real.pi,fun ω => Complex.abs_arg_le_pi _⟩⟩
  simp only [rankPhase,rank_same n l ω η he]

theorem analytic_same (n : ℕ) (z : ℂ) (ω η : ℕ → ℝ)
    (he : ∀ i ∈ middle n, Local.rows E n i ω = Local.rows E n i η) :
    analytic n z ω = analytic n z η := by
  have hs : (∑ j ∈ middle n, term n z j ω) = ∑ j ∈ middle n, term n z j η :=
    Finset.sum_congr rfl fun j hj => congrArg (rowWeight n z) (he j hj)
  rw [analytic,block,block,hs]

theorem analytic_past (n : ℕ) (z : ℂ) (L : ℂ →L[ℝ] ℝ) :
    Past (Local.rows E n) (k n) (fun ω => L (analytic n z ω)) := by
  refine ⟨fun ω η he => congrArg L (analytic_same n z ω η
    (fun i hi => he i (Finset.mem_Ico.mp hi).2)),?_⟩
  let B := ∑ m ∈ Finset.Icc 1 n, ‖(m:ℂ)^exponent n z‖
  have hb (m) : ‖rowWeight n z m‖ ≤ B := by
    unfold rowWeight
    split
    · rename_i hm
      exact Finset.single_le_sum (f := fun i : ℕ => ‖(i:ℂ)^exponent n z‖)
        (fun _ _ => norm_nonneg _) hm
    · rw [norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  let S := fun w => ∑ j ∈ middle n, term n z j w
  let c : ℂ := Real.sqrt (t n / H n)
  refine ⟨‖L‖ * (‖c‖ * ((middle n).card * B + ‖∫ η, S η ∂μ‖)),fun ω => ?_⟩
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  change ‖c * (S ω - ∫ η, S η ∂μ)‖ ≤ _
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add ?_ le_rfl)) (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul (middle n)
    (fun j => ‖term n z j ω‖) B (fun j _ => hb _)

theorem analyticPhase_past (x c : Fin D → ℝ) (n : ℕ) :
    Past (Local.rows E n) (k n) (analyticPhase x c n) := by
  let g := fun (i : Fin D) (ω : ℕ → ℝ) => c i * (analytic n (x i:ℂ) ω).re
  have ha (i : Fin D) : Past (Local.rows E n) (k n) (g i) :=
    (Past.const (c i)).mul (analytic_past n _ Complex.reCLM)
  suffices ∀ s : Finset (Fin D), Past (Local.rows E n) (k n) (fun ω => ∑ i ∈ s, g i ω)
    from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Past.const (M := Local.rows E n) (k := k n) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).add ih

private theorem factors {F : (ℕ → ℝ) → ℂ} {n : ℕ} {s : Finset ℕ}
    (h : ∀ ω η, (∀ i ∈ s, Local.rows E n i ω = Local.rows E n i η) → F ω = F η) :
    ∃ g : (s → ℕ) → ℂ, F = g ∘ (fun ω (i : s) => Local.rows E n i.val ω) := by
  let vec := fun ω (i : s) => Local.rows E n i.val ω
  refine ⟨Function.extend vec F (fun _ => 0),?_⟩
  funext ω
  have hh : ∃ η, vec η = vec ω := ⟨ω,rfl⟩
  change F ω = Function.extend vec F (fun _ => 0) (vec ω)
  simp only [Function.extend, dif_pos hh]
  exact h _ _ fun i hi => (congrFun hh.choose_spec ⟨i,hi⟩).symm

theorem separated (x c : Fin D → ℝ) (b : Fin r → ℝ) (n : ℕ) :
    (∫ ω, wave (analyticPhase x c n ω) * wave (rankPhase b n (d n) ω) ∂μ) =
      (∫ ω, wave (analyticPhase x c n ω) ∂μ) *
       ∫ ω, wave (rankPhase b n (d n) ω) ∂μ := by
  let F := fun ω => wave (analyticPhase x c n ω)
  let G := fun ω => wave (rankPhase b n (d n) ω)
  have h1 : ∀ ω η, (∀ i ∈ middle n, Local.rows E n i ω = Local.rows E n i η) → F ω = F η := by
    intro ω η he
    simp only [F,analyticPhase,analytic_same n _ ω η he]
  have h2 : ∀ ω η, (∀ i ∈ Finset.range (d n), Local.rows E n i ω = Local.rows E n i η) →
      G ω = G η := by
    intro ω η he
    exact congrArg wave ((rankPhase_past b n _).same _ _
      (fun i hi => he i (Finset.mem_range.mpr hi)))
  obtain ⟨f,hf⟩ := factors h1
  obtain ⟨g,hg⟩ := factors h2
  have hd : Disjoint (middle n) (Finset.range (d n)) :=
    Finset.disjoint_left.mpr fun _ hi hj =>
      (not_lt_of_ge (Finset.mem_Ico.mp hi).1) (Finset.mem_range.mp hj)
  have hm : ∀ i, Measurable (Local.rows E n i) :=
    Conditioning.row_measurable unit_rows.scaled _
  have hi : iIndepFun (Local.rows E n) μ := Conditioning.row_independent unit_rows.scaled _
  have hfg : IndepFun F G μ := by
    rw [hf,hg]
    exact (hi.indepFun_finset _ _ hd hm).comp (measurable_of_countable f) (measurable_of_countable g)
  have hF : Measurable F := by
    rw [hf]
    exact (measurable_of_countable f).comp (measurable_pi_lambda _ fun i => hm i.val)
  have hG : Measurable G := by
    rw [hg]
    exact (measurable_of_countable g).comp (measurable_pi_lambda _ fun i => hm i.val)
  have he := integral_map (μ := μ) (hF.prodMk hG).aemeasurable
    (f := fun z : ℂ × ℂ => z.1*z.2) (measurable_fst.mul measurable_snd).aestronglyMeasurable
  rw [(indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).mp hfg] at he
  have hμF : IsFiniteMeasure (μ.map F) := Measure.isFiniteMeasure_map _ _
  have hμG : IsFiniteMeasure (μ.map G) := Measure.isFiniteMeasure_map _ _
  refine he.symm.trans ?_
  rw [integral_prod_mul (fun x : ℂ => x) (fun y : ℂ => y),
    integral_map (f := fun x : ℂ => x) hF.aemeasurable measurable_id.aestronglyMeasurable,
    integral_map (f := fun x : ℂ => x) hG.aemeasurable measurable_id.aestronglyMeasurable]

private theorem ranks_converge {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    ∀ᵐ ω ∂μ, ∀ j, Tendsto (fun n => rankValue n (L n) ω j) atTop
      (𝓝 (RankTransfer.raw (p := 2) (by norm_num) E ω j)) := by
  have hi := unit_rows.scaled
  filter_upwards [Extremes.lp_ae hi (show (1:ℝ) < 2 by norm_num),
    Extremes.no_ties hi, Extremes.positive_ae hi] with ω hl ht hp
  let x := RankTransfer.row E ω
  have hw : Memℓp x 2 := memℓp_gen (by simpa only [ENNReal.toReal_ofNat] using hl)
  let y : Vague.Seq 2 := ⟨x,hw⟩
  have hy : ∀ j, 0 ≤ y j := fun j => (hp j).le
  have hlim := Vague.coupled_ranked_limit (p := 2) (by norm_num)
    (hL.comp (tendsto_add_atTop_nat 1)) (fun i => t_pos (Nat.succ_pos i))
    (RankTransfer.mesh_zero.comp (tendsto_add_atTop_nat 1)) y hy ht
  intro j
  have hc : Continuous (fun a : Vague.Seq 2 => a j) :=
    (continuous_apply j).comp lp.uniformContinuous_coe.continuous
  rw [RankTransfer.raw,dif_pos hw]
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact (hc.tendsto _).comp hlim

theorem rankPhase_meas (b : Fin r → ℝ) (n l : ℕ) :
    Measurable (rankPhase b n l) := by
  obtain ⟨f,he⟩ := (rankPhase_past b n l).factor
  rw [he]
  exact (measurable_of_countable f).comp (measurable_pi_lambda _ fun i =>
    Conditioning.row_measurable unit_rows.scaled _ i.val)

theorem rank_error (b : Fin r → ℝ) :
    Tendsto (fun n => ∫ ω, ‖wave (rankPhase b n (RankTransfer.J n) ω) -
      wave (rankPhase b n (d n) ω)‖ ∂μ) atTop (𝓝 0) := by
  let f := fun n ω => ‖wave (rankPhase b n (RankTransfer.J n) ω) -
    wave (rankPhase b n (d n) ω)‖
  have hz : (∫ _ : ℕ → ℝ, (0:ℝ) ∂μ) = 0 := integral_zero _ _
  rw [← hz]
  apply tendsto_integral_of_dominated_convergence (F := f) (fun _ => (2:ℝ))
  · exact fun _ => ((wave_continuous.measurable.comp (rankPhase_meas b _ _)).sub
      (wave_continuous.measurable.comp (rankPhase_meas b _ _))).norm.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    refine Eventually.of_forall fun ω => ?_
    unfold f
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  · filter_upwards [ranks_converge RankTransfer.J_grows, ranks_converge d_grows] with ω hJ hd
    have h₁ := (wave_continuous.tendsto _).comp (tendsto_finset_sum Finset.univ
      (fun i : Fin r => fun _ => (hJ i.val).const_mul (b i)))
    have h₂ := (wave_continuous.tendsto _).comp (tendsto_finset_sum Finset.univ
      (fun i : Fin r => fun _ => (hd i.val).const_mul (b i)))
    simpa only [f,wave_rankPhase,Function.comp_def,sub_self,norm_zero] using (h₁.sub h₂).norm

end Window.Blocks
