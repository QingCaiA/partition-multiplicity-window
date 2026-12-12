import Window.BinCov

/-!
# Uniform occupancy asymptotics on compact positive intervals

The first intensity and the row probabilities are monotone in the bin.
The pair intensity depends monotonically on the sum of the bin indices.
Bracketing by converging mesh points and compactness upgrades the
pointwise limits to statements uniform over every fixed compact range.
The final estimate gives a quadratic remainder for the pair absence ratio.
-/

noncomputable section
open Filter Set Topology
open scoped Topology
namespace Window.BinCov
open Window.Model

/-- Values on varying ordered meshes. We only require monotonicity with
respect to the coordinate, so distinct indices may share a coordinate. -/
private theorem uniform_antitone {ι : Type*} (coord : ℕ → ι → ℝ)
    (rep : ℕ → ℝ → ι) (F : ℕ → ι → ℝ) (G : ℝ → ℝ)
    (hmono : ∀ n, 0 < n → ∀ i j, coord n i ≤ coord n j → F n j ≤ F n i)
    (hmesh : ∀ x : ℝ, 0 < x → Tendsto (fun n => coord n (rep n x)) atTop (𝓝 x))
    (hlim : ∀ x : ℝ, 0 < x → Tendsto (fun n => F n (rep n x)) atTop (𝓝 (G x)))
    (hc : ∀ x : ℝ, 0 < x → ContinuousAt G x)
    {s : Set ℝ} (hs : IsCompact s) (hp : ∀ x ∈ s, 0 < x)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ i, coord n i ∈ s → |F n i - G (coord n i)| < η := by
  let P := fun u : ℕ × ℝ => ∀ i, coord u.1 i = u.2 → |F u.1 i - G u.2| < η
  have hlocal (x : ℝ) (hx : x ∈ s) : ∀ᶠ u in (atTop : Filter ℕ) ×ˢ 𝓝 x, P u := by
    have hpos := hp x hx
    obtain ⟨δ,hδ,hmod⟩ := Metric.continuousAt_iff.mp (hc x hpos) (η/4) (by positivity)
    let t := min (x/2) (δ/2)
    have ht : 0<t := lt_min (half_pos hpos) (half_pos hδ)
    have he : t<δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hl : 0 < x-t := sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self hpos))
    have hr : 0 < x+t := add_pos hpos ht
    have hL := hmod (x := x-t) (by
      rw [Real.dist_eq, sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos ht]; exact he)
    have hR := hmod (x := x+t) (by
      rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos ht]; exact he)
    have hn : ∀ᶠ n in atTop, 0 < n ∧ coord n (rep n (x-t)) < x - t/2 ∧
        x + t/2 < coord n (rep n (x+t)) ∧
        dist (F n (rep n (x-t))) (G (x-t)) < η/4 ∧
        dist (F n (rep n (x+t))) (G (x+t)) < η/4 :=
      (eventually_gt_atTop (0:ℕ)).and
        (((hmesh _ hl).eventually_lt_const (by linarith)).and
          (((hmesh _ hr).eventually_const_lt (by linarith)).and
            ((Metric.tendsto_nhds.mp (hlim _ hl) _ (by positivity)).and
              (Metric.tendsto_nhds.mp (hlim _ hr) _ (by positivity)))))
    have hv : ∀ᶠ y in 𝓝 x, dist y x < t/2 := Metric.ball_mem_nhds _ (half_pos ht)
    filter_upwards [hn.prod_mk hv] with u hu
    obtain ⟨⟨hn',h1,h2,h3,h4⟩,hy⟩ := hu
    have h5 := hmod (hy.trans ((half_lt_self ht).trans he))
    intro i hi
    simp only [Real.dist_eq, abs_lt] at hy h3 h4 hL hR h5
    have h6 := hmono u.1 hn' (rep u.1 (x-t)) i (by linarith)
    have h7 := hmono u.1 hn' i (rep u.1 (x+t)) (by linarith)
    rw [abs_lt]
    constructor <;> linarith
  have h : ∀ᶠ u in (atTop : Filter ℕ) ×ˢ 𝓝ˢ s, P u :=
    hs.mem_prod_nhdsSet_of_forall hlocal
  exact h.curry.mono fun n hn i hi => hn.self_of_nhdsSet _ hi i rfl

private theorem p_mono {n : ℕ} (hn : 0<n) (j : ℕ) {m l : ℕ} (hm : m ≤ l) :
    p n j l ≤ p n j m := by
  unfold p Localization.mass
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (Extremes.q_lt_one (t_pos hn) j).le)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hm))
    (neg_nonpos.mpr (t_pos hn).le)

private theorem coord_mono {n : ℕ} (hn : 0<n) {m l : ℕ}
    (h : eps n * m ≤ eps n * l) : m ≤ l :=
  Nat.cast_le.mp (le_of_mul_le_mul_left h (eps_pos hn))

theorem uniform_intensity1 {a b η : ℝ} (ha : 0<a) (hη : 0<η) :
    ∀ᶠ n in atTop, ∀ m : ℕ, eps n * m ∈ Icc a b →
      |intensity1 n m - 1 / (eps n*m)^2| < η := by
  refine uniform_antitone (fun n m => eps n * (m:ℕ)) bin intensity1 (fun x => 1/x^2)
    ?_ (fun _ hx => right_lim hx) (fun _ hx => intensity1_lim hx) ?_ isCompact_Icc
    (fun _ h => ha.trans_le h.1) hη
  · intro n hn i j h
    exact Finset.sum_le_sum (fun k _ => p_mono hn k (coord_mono hn h))
  · intro x hx
    fun_prop (disch := positivity)

theorem uniform_Q {a b η : ℝ} (ha : 0<a) (hη : 0<η) :
    ∀ᶠ n in atTop, ∀ m : ℕ, eps n * m ∈ Icc a b →
      |Q n m - Real.exp (-1/(eps n*m)^2)| < η := by
  have h := uniform_antitone (fun n m => eps n * (m:ℕ)) bin (fun n m => -Q n m)
    (fun x => -Real.exp (-1/x^2))
    (fun n hn i j he => neg_le_neg (Finset.prod_le_prod
      (fun k _ => sub_nonneg.mpr (p_le_one hn k i))
      (fun k _ => sub_le_sub_left (p_mono hn k (coord_mono hn he)) _)))
    (fun _ hx => right_lim hx) (fun _ hx => (Q_limit hx).neg)
    (fun x hx => by fun_prop (disch := positivity)) (isCompact_Icc (a := a) (b := b))
    (fun _ he => ha.trans_le he.1) hη
  filter_upwards [h] with n hn
  intro m hm
  simpa only [neg_sub_neg,abs_sub_comm (Real.exp _) (Q n m)] using hn m hm

private theorem pair_mono {n : ℕ} (hn : 0<n) (j : ℕ) {m l M L : ℕ}
    (h : m+l ≤ M+L) : p n j M * p n j L ≤ p n j m * p n j l := by
  have he (r s : ℕ) : p n j r * p n j s =
      (1 - Extremes.q (t n) j)^2 * Real.exp (-t n * (((j+1)*(r+s) : ℕ) : ℝ)) := by
    unfold p Localization.mass
    rw [mul_mul_mul_comm,← Real.exp_add,← sq,Nat.mul_add,Nat.cast_add,mul_add]
  rw [he,he]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ h))
    (neg_nonpos.mpr (t_pos hn).le)

private def midpoint (n : ℕ) (i : ℕ × ℕ) :=
  (eps n * i.1 + eps n * i.2)/2

theorem uniform_intensity2 {a b η : ℝ} (ha : 0<a) (hη : 0<η) :
    ∀ᶠ n in atTop, ∀ m l : ℕ, eps n * m ∈ Icc a b → eps n * l ∈ Icc a b →
      |intensity2 n m l / eps n - 2 / (eps n*m + eps n*l)^3| < η := by
  have hmono : ∀ n, 0<n → ∀ i j : ℕ × ℕ, midpoint n i ≤ midpoint n j →
      intensity2 n j.1 j.2 / eps n ≤ intensity2 n i.1 i.2 / eps n := by
    intro n hn i j h
    have hh : i.1+i.2 ≤ j.1+j.2 := by
      apply coord_mono hn
      rw [Nat.cast_add,Nat.cast_add,mul_add,mul_add]
      unfold midpoint at h
      linarith
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun k _ => pair_mono hn k hh)) (eps_pos hn).le
  have hmesh (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n => midpoint n (bin n x,bin n x)) atTop (𝓝 x) := by
    simp only [midpoint,add_self_div_two]
    exact right_lim hx
  have h := uniform_antitone midpoint (fun n x => (bin n x,bin n x))
    (fun n i => intensity2 n i.1 i.2 / eps n) (fun x => 2/(x+x)^3) hmono hmesh
    (fun _ hx => intensity2_lim hx hx) (fun x hx => by fun_prop (disch := positivity))
    (isCompact_Icc (a := a) (b := b)) (fun _ he => ha.trans_le he.1) hη
  filter_upwards [h] with n hn
  intro m l hm hl
  have hm' : midpoint n (m,l) ∈ Icc a b := by
    unfold midpoint
    simp only [mem_Icc]
    constructor <;> linarith [hm.1,hm.2,hl.1,hl.2]
  have e : midpoint n (m,l) + midpoint n (m,l) = eps n*m + eps n*l := by
    unfold midpoint
    dsimp only
    ring
  simpa only [e] using hn (m,l) hm'

theorem uniform_row_probability {a : ℝ} (ha : 0<a) {n : ℕ} (hn : 0<n)
    {m : ℕ} (hm : a ≤ eps n*m) (j : ℕ) :
    0 ≤ p n j m ∧ p n j m ≤ eps n/a :=
  ⟨p_nonneg hn _ _, p_small hn ha hm j⟩

private theorem defect_lower {v δ : ℝ} (h : 0 ≤ v)
    (hlo : v / (1+v) ≤ δ) : v - δ ≤ v^2 := by
  have h' : v - v^2 ≤ v / (1+v) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [pow_nonneg h 3]
  linarith

private theorem defect_upper {v δ u : ℝ} (h : 0 ≤ v) (hu : 0 ≤ u) (hu' : u < 1/2)
    (hhi : δ ≤ v / (1-u)^2) : δ - v ≤ 8*u*v := by
  have hh : δ - v ≤ v * (1 / (1-u)^2 - 1) := by
    rw [mul_sub,mul_one,mul_one_div]
    exact sub_le_sub_right hhi v
  have hp : (1/2 : ℝ)^2 ≤ (1-u)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have he : 1 / (1-u)^2 - 1 ≤ 8*u := by
    rw [sub_le_iff_le_add,div_le_iff₀ (by linarith : 0 < (1-u)^2)]
    linarith [mul_le_mul_of_nonneg_left hp hu,sq_nonneg u]
  rw [mul_comm (8*u)]
  exact hh.trans (mul_le_mul_of_nonneg_left he h)

/-- One constant controls the ratio error on the whole positive tail, without
requiring an upper bound on either scaled bin location. -/
def pair_constant (a : ℝ) :=
  (1/a^2/a)^2 + 8/a * (1/a^2/a)

theorem pair_constant_pos {a : ℝ} (ha : 0<a) : 0 < pair_constant a := by
  unfold pair_constant
  positivity

private theorem Q_pos {a : ℝ} (ha : 0<a) {n m : ℕ} (hn : 0<n)
    (hu : eps n/a < 1/2) (hm : a ≤ eps n*m) : 0 < Q n m :=
  Finset.prod_pos fun j _ => sub_pos.mpr ((p_small hn ha hm j).trans_lt (by linarith))

/-- Quantitative uniform estimate for the finite product defect and the
ratio. The product of the two marginal probabilities is strictly positive. -/
theorem pair_expansion {a : ℝ} (ha : 0<a) {n m l : ℕ} (hn : 0<n)
    (hu : eps n/a < 1/2) (hm : a ≤ eps n*m) (hl : a ≤ eps n*l) :
    0 < Q n m * Q n l ∧
    |defect n m l - intensity2 n m l| ≤ pair_constant a * eps n ^ 2 ∧
    |Q₂ n m l / (Q n m * Q n l) - (1-intensity2 n m l)| ≤ pair_constant a * eps n^2 := by
  have hq := mul_pos (Q_pos ha hn hu hm) (Q_pos ha hn hu hl)
  have he := eps_pos hn
  obtain ⟨heq,hlo,hhi⟩ := defect_estimate hn hu (p_small hn ha hm) (p_small hn ha hl)
  have hv : 0 ≤ intensity2 n m l :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (p_nonneg hn _ _) (p_nonneg hn _ _))
  let C := 1/a^2/a
  have hC : 0 < C := by unfold C; positivity
  have hle : intensity2 n m l ≤ C * eps n :=
    (div_le_iff₀ he).mp (intensity2_bound hn ha hm hl)
  have hh : |defect n m l - intensity2 n m l| ≤ pair_constant a * eps n^2 := by
    change _ ≤ (C^2 + 8/a * C) * eps n^2
    rw [abs_sub_le_iff, add_mul]
    constructor
    · refine (defect_upper hv (div_nonneg he.le ha.le) hu hhi).trans ?_
      refine le_add_of_nonneg_of_le (by positivity) ?_
      exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 8*(eps n/a))).trans_eq (by ring)
    · refine (defect_lower hv hlo).trans ?_
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      simpa only [mul_pow] using pow_le_pow_left₀ hv hle 2
  refine ⟨hq,hh,?_⟩
  have hr : Q₂ n m l / (Q n m * Q n l) = 1 - defect n m l := by
    rw [div_eq_iff hq.ne']
    linarith
  rw [hr,sub_sub_sub_cancel_left,abs_sub_comm]
  exact hh

/-- For distinct m,l, Q₂ is exactly the probability that both values are absent.
Thus this is the O(ε²) error in the product ratio in Section 5. -/
theorem uniform_pair_ratio {a : ℝ} (ha : 0<a) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n in atTop, ∀ m l : ℕ, m ≠ l →
      a ≤ eps n*m → a ≤ eps n*l →
      |Q₂ n m l / (Q n m * Q n l) - (1-intensity2 n m l)| ≤ C * eps n^2 := by
  refine ⟨pair_constant a,pair_constant_pos ha,?_⟩
  have hlim : Tendsto (fun n => eps n/a) atTop (𝓝 0) := by simpa using eps_lim.div_const a
  filter_upwards [eventually_gt_atTop (0:ℕ),
    hlim.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hn hu
  exact fun _ _ _ hm hl => (pair_expansion ha hn hu hm hl).2.2

private theorem exp_bounds (x : ℝ) :
    0 ≤ Real.exp (-1/x^2) ∧ Real.exp (-1/x^2) ≤ 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))⟩

private theorem product_error {x y x' y' δ : ℝ}
    (h1 : 0 ≤ x ∧ x ≤ 1) (h2 : 0 ≤ y' ∧ y' ≤ 1)
    (hx : |x-x'| ≤ δ) (hy : |y-y'| ≤ δ) :
    |x*y - x'*y'| ≤ 2*δ := by
  rw [show x*y - x'*y' = x * (y-y') + (x-x') * y' by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul,abs_of_nonneg h1.1,abs_of_nonneg h2.1,two_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) h1.2).trans hy)
    ((mul_le_of_le_one_right (abs_nonneg _) h2.2).trans hx)

theorem uniform_diagonal {a b η : ℝ} (ha : 0<a) (hη : 0<η) :
    ∀ᶠ n in atTop, ∀ m : ℕ, eps n * m ∈ Icc a b →
      |diagonal n m - (Real.exp (-1/(eps n*m)^2) - Real.exp (-2/(eps n*m)^2))| < η := by
  filter_upwards [uniform_Q (b := b) ha hη,eventually_gt_atTop (0:ℕ)] with n h hn
  intro m hm
  let x := eps n * m
  let A := Real.exp (-1/x^2)
  have e : Real.exp (-2/x^2) = A^2 := by
    unfold A
    rw [sq (Real.exp _),← Real.exp_add]
    congr 1
    ring
  have hc : |1 - Q n m - A| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := Q_bounds hn m
    have h₃ : 0 ≤ A ∧ A ≤ 1 := exp_bounds x
    rw [abs_le]
    constructor <;> linarith
  change |Q n m - Q n m ^ 2 - (A - Real.exp (-2/x^2))| < η
  rw [e,show Q n m - Q n m ^ 2 - (A-A^2) = (Q n m-A) * (1-Q n m-A) by ring,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans_lt (h m hm)

private theorem off_error {u v U V D I I' C δ R : ℝ}
    (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1)
    (hUV : 0≤U ∧ U≤1) (hV : 0≤V ∧ V≤1)
    (h1 : |u-U| ≤ δ) (h2 : |v-V| ≤ δ) (h3 : |I-I'| ≤ δ)
    (hi : 0 ≤ I) (hic : I ≤ C) (hd : |D-I| ≤ R) :
    |u*v*D - U*V*I'| ≤ R + (2*C+1)*δ := by
  have he := product_error hu hV h1 h2
  have h4 : |u*v*(D-I)| ≤ R := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hu.1 hv.1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ hu.2 hv.1 hv.2)).trans hd
  have h5 : |(u*v-U*V)*I| ≤ 2*δ*C := by
    rw [abs_mul,abs_of_nonneg hi]
    exact mul_le_mul he hic hi ((abs_nonneg _).trans he)
  have h6 : |U*V*(I-I')| ≤ δ := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hUV.1 hV.1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ hUV.2 hV.1 hV.2)).trans h3
  rw [show u*v*D - U*V*I' = (u*v*(D-I) + (u*v-U*V)*I) + U*V*(I-I') by ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h4 h5)) h6).trans ?_)
  exact le_of_eq (by ring)

/-- Uniformity up to the diagonal, including adjacent distinct bins.
No lower bound on their distance is required. -/
theorem uniform_off {a b η : ℝ} (ha : 0<a) (hη : 0<η) :
    ∀ᶠ n in atTop, ∀ m l : ℕ, m ≠ l →
      eps n * m ∈ Icc a b → eps n * l ∈ Icc a b →
      |off n m l - Real.exp (-1/(eps n*m)^2 - 1/(eps n*l)^2) *
        (2 / (eps n*m + eps n*l)^3)| < η := by
  let C := 1/a^2/a
  let δ := (η/2) / (2*C+1)
  have hC : 0 < C := by unfold C; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : (2*C+1)*δ = η/2 := mul_div_cancel₀ _ (by positivity : 2*C+1 ≠ 0)
  have hsmall : Tendsto (fun n => eps n/a) atTop (𝓝 0) := by simpa using eps_lim.div_const a
  have hrem : Tendsto (fun n => pair_constant a * eps n) atTop (𝓝 0) := by
    simpa only [mul_zero] using eps_lim.const_mul (pair_constant a)
  filter_upwards [eventually_gt_atTop (0:ℕ),uniform_Q (b := b) ha hδ,
    uniform_intensity2 (b := b) ha hδ,
    hsmall.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    hrem.eventually_lt_const (half_pos hη)] with n hn hq hi hu hr
  intro m l hne hm hl
  have he := eps_pos hn
  have hp := p_small hn ha hm.1
  have hp' := p_small hn ha hl.1
  have hdef := (defect_estimate hn hu hp hp').1
  have hcorr := (pair_expansion ha hn hu hm.1 hl.1).2.1
  have hd : |defect n m l / eps n - intensity2 n m l / eps n| ≤
      pair_constant a * eps n := by
    rw [← sub_div,abs_div,abs_of_pos he,div_le_iff₀ he,mul_assoc,← sq]
    exact hcorr
  have h0 : 0 ≤ intensity2 n m l :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (p_nonneg hn _ _) (p_nonneg hn _ _))
  rw [off,if_neg hne,hdef,mul_div_assoc,sub_eq_add_neg (-1 / _),← neg_div,Real.exp_add]
  refine (off_error (Q_bounds hn m) (Q_bounds hn l)
    (exp_bounds _) (exp_bounds _) (hq m hm).le (hq l hl).le (hi m l hm hl).le
    (div_nonneg h0 he.le) (intensity2_bound hn ha hm.1 hl.1) hd).trans_lt ?_
  change pair_constant a * eps n + (2*C+1)*δ < η
  rw [hδ']
  linarith

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : ℕ → Ω → ℝ}

/-- The uniform off-diagonal covariance estimate for the occupancy indicators
of the geometric prefix, with the sign as in equation (8). -/
theorem uniform_covariance (hE : RankWeak.UnitRows μ E)
    {a b η : ℝ} (ha : 0<a) (hη : 0<η) :
    ∀ᶠ n in atTop, ∀ m l : ℕ, m ≠ l →
      eps n * m ∈ Icc a b → eps n * l ∈ Icc a b →
      |entry μ E n m l / eps n + Real.exp (-1/(eps n*m)^2 - 1/(eps n*l)^2) *
        (2 / (eps n*m + eps n*l)^3)| < η := by
  filter_upwards [eventually_gt_atTop (0:ℕ),uniform_off (b := b) ha hη] with n hn h
  intro m l hne hm hl
  rw [entry_eq hE hn,if_neg hne,zero_sub,neg_div,mul_div_cancel_left₀ _ (eps_pos hn).ne',
    neg_add_eq_sub,abs_sub_comm]
  exact h m l hne hm hl

private theorem one_absence (hE : RankWeak.UnitRows μ E)
    {n : ℕ} (hn : 0 < n) (m : ℕ) : μ.real (present E n m)ᶜ = Q n m := by
  have hh : Localization.GeometricRows μ (Local.rows E n) (t n) :=
    Localization.rows_of_exponentials hE.scaled (t_pos hn)
  have h := hh.indep.meas_biInter (S := Finset.range (RankTransfer.J n))
    (s := fun j => {ω | Local.rows E n j ω = m}ᶜ)
    (fun _ _ => MeasurableSet.compl ⟨{m},measurableSet_singleton m,rfl⟩)
  rw [present,Occupancy.hit,compl_compl,Localization.missing,measureReal_def,h,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hm : MeasurableSet {ω | Local.rows E n j ω = m} := hh.meas j (measurableSet_singleton m)
  exact (measureReal_compl (μ := μ) hm).trans (by rw [measureReal_univ_eq_one,hh.prob]; rfl)

private theorem both_absent (hE : RankWeak.UnitRows μ E) {n : ℕ} (hn : 0 < n)
    {m l : ℕ} (hne : m ≠ l) :
    μ.real ((present E n m)ᶜ ∩ (present E n l)ᶜ) = Q₂ n m l := by
  have hh : Localization.GeometricRows μ (Local.rows E n) (t n) :=
    Localization.rows_of_exponentials hE.scaled (t_pos hn)
  have hm (j) : MeasurableSet (present E n j) := Occupancy.hit_meas hh _ _
  have he := entry_eq hE hn m l
  rw [entry,off,if_neg hne,if_neg hne,mul_div_cancel₀ _ (eps_pos hn).ne',
    ← one_absence hE hn m,← one_absence hE hn l,
    measureReal_compl (hm m),measureReal_compl (hm l),measureReal_univ_eq_one] at he
  rw [← compl_union,measureReal_compl ((hm m).union (hm l)),measureReal_univ_eq_one]
  linarith [measureReal_union_add_inter (μ := μ) (s := present E n m) (hm l)]

/-- The product expansion as a ratio of actual absence probabilities, with
a common deterministic constant for all distinct bins above the threshold. -/
theorem uniform_absence_ratio (hE : RankWeak.UnitRows μ E) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ m l : ℕ, m ≠ l → a ≤ eps n*m → a ≤ eps n*l →
      0 < μ.real (present E n m)ᶜ * μ.real (present E n l)ᶜ ∧
      |μ.real ((present E n m)ᶜ ∩ (present E n l)ᶜ) /
         (μ.real (present E n m)ᶜ * μ.real (present E n l)ᶜ) -
         (1 - intensity2 n m l)| ≤ pair_constant a * eps n^2 := by
  have hlim : Tendsto (fun n => eps n/a) atTop (𝓝 0) := by simpa using eps_lim.div_const a
  filter_upwards [eventually_gt_atTop (0:ℕ),
    hlim.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hn hu
  intro m l hne hm hl
  rw [one_absence hE hn m,one_absence hE hn l,both_absent hE hn hne]
  have h := pair_expansion ha hn hu hm hl
  exact ⟨h.1,h.2.2⟩

end Window.BinCov
