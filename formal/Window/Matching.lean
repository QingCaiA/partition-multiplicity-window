import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite uncrossing used in the original argument for (6).
RankTail.lean separately gives the quantitative bounds, including the
countable case, by a direct monotone comparison. -/
namespace Window.Matching
open Finset

private theorem chord {p : ℝ} (hp : 1 ≤ p) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (he : t+u=1) (x y : ℝ) :
    |t*x+u*y|^p ≤ t*|x|^p + u*|y|^p := by
  have h := (convexOn_rpow hp).2 (show |x| ∈ Set.Ici (0:ℝ) from abs_nonneg x)
    (show |y| ∈ Set.Ici (0:ℝ) from abs_nonneg y) ht hu he
  simp only [smul_eq_mul] at h
  refine (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith : 0 ≤ p)).trans h
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hu])

theorem uncross {p a b c d : ℝ} (hp : 1 ≤ p) (ha : a ≤ b) (hc : c ≤ d) :
    |a-c|^p + |b-d|^p ≤ |a-d|^p + |b-c|^p := by
  rcases ha.eq_or_lt with rfl|ha
  · exact le_of_eq (add_comm _ _)
  let L := b-a+(d-c)
  have hl : 0 < L := by unfold L; linarith
  let t := (b-a)/L
  let u := (d-c)/L
  have ht : 0 ≤ t := div_nonneg (by linarith) hl.le
  have hu : 0 ≤ u := div_nonneg (by linarith) hl.le
  have hs : t+u=1 := by unfold t u; rw [← add_div]; exact div_self hl.ne'
  have hx : t*(a-d)+u*(b-c)=a-c := by
    unfold t u
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hl.ne']
    unfold L; ring
  have hy : u*(a-d)+t*(b-c)=b-d := by
    unfold t u
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hl.ne']
    unfold L; ring
  have h₁ := chord hp ht hu hs (a-d) (b-c)
  have h₂ := chord hp hu ht ((add_comm _ _).trans hs) (a-d) (b-c)
  rw [hx] at h₁
  rw [hy] at h₂
  rw [show u = 1-t by linarith] at h₁ h₂
  linarith

variable {ι : Type*} [LinearOrder ι] {p : ℝ}

/-- A cost inequality on every finite set preserved by the matching. -/
theorem finite_matching (hp : 1 ≤ p) {f g : ι → ℝ} (hf : Antitone f) (hg : Antitone g)
    (s : Finset ι) (σ : Equiv.Perm ι) (hs : ∀ i ∈ s, σ i ∈ s) :
    ∑ i ∈ s, |f i-g i|^p ≤ ∑ i ∈ s, |f i-g (σ i)|^p := by
  induction s using Finset.strongInductionOn generalizing σ with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hne
    · simp [he]
    let a := s.min' hne
    have ha : a ∈ s := min'_mem s hne
    let j := σ.symm a
    have hj : j ∈ s := by
      have hss : s.image σ = s := Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr hs) (by rw [Finset.card_image_of_injective _ σ.injective])
      obtain ⟨i,hi,e⟩ := mem_image.mp (hss.symm ▸ ha : a ∈ s.image σ)
      exact show σ.symm a ∈ s from (congrArg σ.symm e ▸ by simpa using hi)
    have hj' : σ j = a := σ.apply_symm_apply _
    let τ := (Equiv.swap a j).trans σ
    have ht : τ a = a := by simp [τ,hj']
    have hpres : ∀ i ∈ s.erase a, τ i ∈ s.erase a := by
      intro i hi
      obtain ⟨hia,his⟩ := mem_erase.mp hi
      refine mem_erase.mpr ⟨fun e => hia (τ.injective (e.trans ht.symm)), hs _ ?_⟩
      by_cases hij : i = j
      · simpa [hij] using ha
      · rwa [Equiv.swap_apply_of_ne_of_ne hia hij]
    have hind := ih (s.erase a) (erase_ssubset ha) τ hpres
    have hfix : ∑ i ∈ s, |f i-g i|^p ≤ ∑ i ∈ s, |f i-g (τ i)|^p := by
      rw [← sum_erase_add _ _ ha, ← sum_erase_add s (fun i => |f i - g (τ i)|^p) ha, ht]
      exact add_le_add hind le_rfl
    refine hfix.trans ?_
    by_cases haj : a = j
    · simp [τ,haj]
    have hjm : j ∈ s.erase a := mem_erase.mpr ⟨Ne.symm haj,hj⟩
    have htj : τ j = σ a := by simp [τ]
    have heq : ∑ i ∈ (s.erase a).erase j, |f i - g (τ i)|^p =
        ∑ i ∈ (s.erase a).erase j, |f i - g (σ i)|^p := by
      apply Finset.sum_congr rfl
      intro i hi
      have h1 := (mem_erase.mp hi).1
      have h2 := (mem_erase.mp (mem_erase.mp hi).2).1
      simp [τ,Equiv.swap_apply_of_ne_of_ne h2 h1]
    have hh := uncross hp (hf (min'_le s _ hj)) (hg (min'_le s _ (hs a ha)))
    change |f j-g (σ a)|^p + |f a-g a|^p ≤ |f j-g a|^p + |f a-g (σ a)|^p at hh
    rw [← sum_erase_add _ _ ha, ← sum_erase_add s (fun i => |f i-g (σ i)|^p) ha,
      ← sum_erase_add _ _ hjm,
      ← sum_erase_add (s.erase a) (fun i => |f i-g (σ i)|^p) hjm,
      heq,ht,htj,hj', add_assoc,add_assoc]
    exact add_le_add le_rfl hh

theorem optimal {n : ℕ} (hp : 1 ≤ p) {f g : Fin n → ℝ} (hf : Antitone f)
    (hg : Antitone g) (σ : Equiv.Perm (Fin n)) :
    ∑ i, |f i - g i|^p ≤ ∑ i, |f i - g (σ i)|^p :=
  finite_matching hp hf hg Finset.univ σ (fun _ _ => mem_univ _)

end Window.Matching
