import Window.JointTight
import Window.JointProduct

/-!
# Separating phases for the joint convergence theorem

The imaginary parts of real-site evaluations vanish on both the partitions
and the limiting paths. We allow them in separating observables without
requiring any additional convergence input.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal Window.Derivatives
namespace Window.Joint
open Window.Derivatives Window.Cylinders Window.JointCriterion

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

abbrev Space (p : ℝ≥0∞) (k : ℕ) [Fact (1 ≤ p)] :=
  Entire × Vague.Seq p × (Fin k → ℝ)

def Axis (z : Space p k) := ∀ x : ℝ, (z.1.val (x:ℂ)).im = 0

def phase (d : ℕ) (a b : ℕ → ℝ) (v : Fin k → ℝ) (z : Space p k) :=
  (∑ i ∈ Finset.range d, a i * realTrace z.1 (site i)) +
    (∑ i ∈ Finset.range d, b i * z.2.1 i) + ∑ i, v i * z.2.2 i

private def ends (d : ℕ) (a : ℕ → ℝ) := ∀ j, d ≤ j → a j = 0

private theorem phase_extend {d D : ℕ} (hd : d ≤ D) {a b : ℕ → ℝ}
    (ha : ends d a) (hb : ends d b) (v : Fin k → ℝ) (z : Space p k) :
    phase d a b v z = phase D a b v z := by
  unfold phase
  congr 2
  · apply Finset.sum_subset (Finset.range_mono hd)
    intro j _ hj
    rw [ha j (le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))),zero_mul]
  · apply Finset.sum_subset (Finset.range_mono hd)
    intro j _ hj
    rw [hb j (le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))),zero_mul]

def phases (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) : Submodule ℝ C(Space p k,ℝ) where
  carrier := {g | ∃ d, ∃ a b : ℕ → ℝ, ∃ v : Fin k → ℝ, ends d a ∧ ends d b ∧
    ∀ z, Axis z → g z = phase d a b v z}
  zero_mem' := by
    exact ⟨0,0,0,0,fun _ _ => rfl,fun _ _ => rfl, fun z _ => by simp [phase]⟩
  add_mem' := by
    rintro g h ⟨d,a,b,v,ha,hb,hg⟩ ⟨e,A,B,V,hA,hB,hh⟩
    refine ⟨max d e,a+A,b+B,v+V,?_,?_,?_⟩
    · intro i hi
      simp [ha i ((le_max_left d e).trans hi),hA i ((le_max_right d e).trans hi)]
    · intro i hi
      simp [hb i ((le_max_left d e).trans hi),hB i ((le_max_right d e).trans hi)]
    · intro z hz
      rw [ContinuousMap.add_apply, hg z hz, hh z hz,
        phase_extend (le_max_left d e) ha hb, phase_extend (le_max_right d e) hA hB]
      simp only [phase, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
  smul_mem' := by
    rintro r g ⟨d,a,b,v,ha,hb,hg⟩
    refine ⟨d,r • a,r • b,r • v,?_,?_,?_⟩
    · intro j hj; simp [ha j hj]
    · intro j hj; simp [hb j hj]
    · intro z hz
      rw [ContinuousMap.smul_apply,hg z hz]
      simp only [phase,Pi.smul_apply,smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_add]

private def spike {ι : Type} [DecidableEq ι] (i : ι) (j : ι) : ℝ :=
  if i = j then 1 else 0

private theorem spike_ends (i : ℕ) : ends (i+1) (spike i) :=
  fun j hj => if_neg (by omega)

private def atSite (p : ℝ≥0∞) [Fact (1 ≤ p)] (k i : ℕ) : C(Space p k,ℂ) :=
  ⟨fun z => z.1.val (site i : ℂ), (continuous_eval_const _).comp
    (continuous_subtype_val.comp continuous_fst)⟩

theorem phase_separation : Separates (phases p k) := by
  intro x y hxy
  by_contra! h
  apply hxy
  apply Prod.ext
  · apply determined
    intro i
    let f := atSite p k i
    let a : C(Space p k,ℝ) := ⟨fun z => (f z).re, Complex.continuous_re.comp f.continuous⟩
    let b : C(Space p k,ℝ) := ⟨fun z => (f z).im, Complex.continuous_im.comp f.continuous⟩
    have ha : a ∈ phases p k := by
      refine ⟨i+1,spike i,0,0,spike_ends i,fun _ _ => rfl,fun z _ => ?_⟩
      simp [phase,spike,ite_mul,realTrace,a,f,atSite]
    have hb : b ∈ phases p k := by
      exact ⟨0,0,0,0,fun _ _ => rfl,fun _ _ => rfl, fun z hz => by
        simpa only [phase,Finset.range_zero,Finset.sum_empty,Pi.zero_apply,zero_mul,
          Finset.sum_const_zero,add_zero] using hz (site i)⟩
    exact Complex.ext (h ⟨a,ha⟩) (h ⟨b,hb⟩)
  · apply Prod.ext
    · apply Subtype.ext
      funext i
      have hcoe : Continuous (fun r : Vague.Seq p => (r : ℕ → ℝ)) :=
        lp.uniformContinuous_coe.continuous
      let f : C(Space p k,ℝ) := ⟨fun z => z.2.1 i,
        (continuous_apply i).comp (hcoe.comp (continuous_fst.comp continuous_snd))⟩
      have hf : f ∈ phases p k := by
        refine ⟨i+1,0,spike i,0,fun _ _ => rfl,spike_ends i,fun z _ => ?_⟩
        simp [f,phase,spike,ite_mul]
      exact h ⟨f,hf⟩
    · funext i
      let f : C(Space p k,ℝ) := ⟨fun z => z.2.2 i,
        (continuous_apply i).comp (continuous_snd.comp continuous_snd)⟩
      have hf : f ∈ phases p k := by
        refine ⟨0,0,0,spike i,fun _ _ => rfl,fun _ _ => rfl,fun z _ => ?_⟩
        simp [f,phase,spike,ite_mul]
      exact h ⟨f,hf⟩

open Window.Fourier

def gaussWave {d : ℕ} (x c : Fin d → ℝ) (G : Entire) :=
  wave (∑ i, c i * realTrace G (x i))

def rankWave {r : ℕ} (b : Fin r → ℝ) (R : Vague.Seq p) :=
  wave (∑ i, b i * R i.val)

def occupancyWave (v Z : Fin k → ℝ) := wave (∑ i, v i * Z i)

theorem continuous_gaussWave {d : ℕ} (x c : Fin d → ℝ) : Continuous (gaussWave x c) := by
  refine wave_continuous.comp (continuous_finset_sum _ fun i _ => continuous_const.mul ?_)
  exact Complex.continuous_re.comp ((continuous_eval_const _).comp continuous_subtype_val)

theorem continuous_rankWave {r : ℕ} (b : Fin r → ℝ) : Continuous (rankWave (p := p) b) := by
  refine wave_continuous.comp (continuous_finset_sum _ fun i _ => continuous_const.mul ?_)
  exact (continuous_apply i.val).comp lp.uniformContinuous_coe.continuous

theorem continuous_occupancyWave (v : Fin k → ℝ) : Continuous (occupancyWave v) :=
  wave_continuous.comp (continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i))

theorem phase_form (θ : phases p k) :
    ∃ d : ℕ, ∃ x a b : Fin d → ℝ, ∃ v : Fin k → ℝ,
      ∀ z : Space p k, Axis z → wave (θ.val z) =
        gaussWave x a z.1 * rankWave b z.2.1 * occupancyWave v z.2.2 := by
  obtain ⟨d,a,b,v,_,_,he⟩ := θ.property
  refine ⟨d,fun i => site i.val,fun i => a i.val,fun i => b i.val,v,fun z hz => ?_⟩
  rw [he z hz, phase, wave_add, wave_add,
    ← Fin.sum_univ_eq_sum_range (fun i => a i * realTrace z.1 (site i)),
    ← Fin.sum_univ_eq_sum_range (fun i => b i * z.2.1 i)]
  rfl

end Window.Joint
