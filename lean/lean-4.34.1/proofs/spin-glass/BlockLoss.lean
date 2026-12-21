module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
@[expose] public section

/-!
# Deterministic block losses for the long-range chain

We prove the many-child estimate in `eq:loss`, the passage from pair bounds
to the mean loss, and telescoping with arbitrary compatible weights.
These statements do not assume independence between the child overlaps.
-/

namespace BlockLoss
open MeasureTheory
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

def avg (w q : I → ℝ) : ℝ := ∑ i, w i * q i

def mag (w q : I → ℝ) : ℝ := ∑ i, w i * |q i|

def loss (w q : I → ℝ) : ℝ := mag w q - |avg w q|

def neg (x : ℝ) : ℝ := max 0 (-x)

theorem loss_nonneg {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (q : I → ℝ) :
    0 ≤ loss w q := by
  unfold loss mag avg
  apply sub_nonneg.mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => by rw [abs_mul, abs_of_nonneg (hw i)]

private theorem neg_twice (x : ℝ) : 2 * neg x = |x| - x := by
  rcases le_total x 0 with h | h
  · rw [neg, max_eq_right (neg_nonneg.mpr h), abs_of_nonpos h]
    ring
  · rw [neg, max_eq_left (neg_nonpos.mpr h), abs_of_nonneg h]
    ring

/-- An exact identity before discarding the nonnegative linear loss term. -/
theorem loss_identity (w q : I → ℝ) :
    2 * (∑ i, ∑ j, w i * w j * neg (q i * q j)) =
      mag w q ^ 2 - avg w q ^ 2 := by
  unfold mag avg
  simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_comm 2, mul_assoc, neg_twice, abs_mul]
  ring

/-- `eq:loss`. This part also holds for unnormalized nonnegative weights. -/
theorem loss_sq {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (q : I → ℝ) :
    loss w q ^ 2 ≤ 2 * (∑ i, ∑ j, w i * w j * neg (q i * q j)) := by
  rw [loss_identity]
  have h := mul_nonneg (loss_nonneg hw q) (abs_nonneg (avg w q))
  unfold loss at *
  nlinarith [sq_abs (avg w q)]

/-- A family of child distributions compatible with the weights at two levels. -/
theorem step (u : I → ℝ) (w : J → ℝ) (p : J → I → ℝ)
    (q : I → ℝ) (r : J → ℝ)
    (hpush : ∀ i, ∑ j, w j * p j i = u i)
    (havg : ∀ j, avg (p j) q = r j) :
    ∑ j, w j * loss (p j) q = mag u q - mag w r := by
  have h : ∑ j, w j * mag (p j) q = mag u q := by
    simp only [mag, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hpush]
  simp only [loss, havg, mul_sub, Finset.sum_sub_distrib, h]
  rfl

/-- Levels run from the leaves to the root. Unused labels can have zero mass. -/
theorem telescope (N : ℕ) (w q : ℕ → I → ℝ) (p : ℕ → I → I → ℝ)
    (hpush : ∀ k < N, ∀ i, ∑ j, w (k+1) j * p k j i = w k i)
    (havg : ∀ k < N, ∀ j, avg (p k j) (q k) = q (k+1) j) :
    (∑ k ∈ Finset.range N, ∑ j, w (k+1) j * loss (p k j) (q k)) =
      mag (w 0) (q 0) - mag (w N) (q N) := by
  rw [← Finset.sum_range_sub' (fun k => mag (w k) (q k)) N]
  exact Finset.sum_congr rfl fun k hk =>
    step _ _ _ _ _ (hpush k (Finset.mem_range.mp hk)) (havg k (Finset.mem_range.mp hk))

/-- Average over a uniformly or nonuniformly chosen leaf. The map a gives
the ancestor label on each path. -/
theorem path_average [DecidableEq I] (N : ℕ) (m : J → ℝ)
    (a : ℕ → J → I) (c : ℕ → I → ℝ) :
    (∑ x, m x * ∑ k ∈ Finset.range N, c k (a k x)) =
      ∑ k ∈ Finset.range N, ∑ i, (∑ x, if a k x = i then m x else 0) * c k i := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm (f := fun i x => (if a k x = i then m x else 0) * c k i)]
  simp [ite_mul]

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem int_le_sqrt {f : Ω → ℝ} {c : ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (h : (∫ x, f x ^ 2 ∂μ) ≤ c) : (∫ x, f x ∂μ) ≤ Real.sqrt c := by
  let m := ∫ x, f x ∂μ
  have hlin : (∫ x, (2*m) * f x - m^2 ∂μ) ≤ ∫ x, f x ^ 2 ∂μ := by
    apply integral_mono ((hf.const_mul (2*m)).sub (integrable_const _)) hf2
    intro x
    change 2*m*f x - m^2 ≤ f x ^ 2
    nlinarith [sq_nonneg (f x - m)]
  rw [integral_sub (hf.const_mul (2*m)) (integrable_const _),
    integral_const_mul, integral_const] at hlin
  simp only [probReal_univ, one_smul] at hlin
  apply Real.le_sqrt_of_sq_le
  unfold m at hlin
  linarith

private theorem neg_bound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |neg (a*b)| ≤ 1 := by
  rw [neg, abs_of_nonneg (le_max_left _ _)]
  refine max_le zero_le_one ((neg_le_abs _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha

private theorem mag_le_one {w q : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hq : ∀ i, |q i| ≤ 1) :
    mag w q ≤ 1 := by
  calc
    _ ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => by
      exact mul_le_of_le_one_right (hw i) (hq i)
    _ = 1 := hs

/-- Measurable overlaps in [-1,1] give an integrable loss under any probability. -/
theorem integrable_loss {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {q : Ω → I → ℝ} (hm : ∀ i, Measurable (fun x => q x i))
    (hq : ∀ x i, |q x i| ≤ 1) :
    Integrable (fun x => loss w (q x)) μ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold loss mag avg
    fun_prop
  · rw [Real.norm_eq_abs, abs_of_nonneg (loss_nonneg hw _)]
    exact (sub_le_self _ (abs_nonneg _)).trans (mag_le_one hw hs (hq x))

/-- `eq:lossbound`. Only the off-diagonal pairs need a bound. The measure
can combine the Gibbs law with the law of the couplings. -/
theorem expected_loss {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {q : Ω → I → ℝ} (hm : ∀ i, Measurable (fun x => q x i))
    (hq : ∀ x i, |q x i| ≤ 1) {D : ℝ} (hD : 0 ≤ D)
    (hp : ∀ i j, i ≠ j → 0 < w i → 0 < w j → (∫ x, neg (q x i * q x j) ∂μ) ≤ D) :
    (∫ x, loss w (q x) ∂μ) ≤ Real.sqrt (2 * D) := by
  have hl : Integrable (fun x => loss w (q x)) μ := integrable_loss hw hs hm hq
  have hl2 : Integrable (fun x => loss w (q x) ^ 2) μ := by
    simp only [sq]
    apply hl.mul_bdd hl.aestronglyMeasurable (c := 1)
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (loss_nonneg hw _)]
    exact (sub_le_self _ (abs_nonneg _)).trans (mag_le_one hw hs (hq x))
  have hn (i j : I) : Integrable (fun x => neg (q x i * q x j)) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · apply Measurable.aestronglyMeasurable
      unfold neg
      fun_prop
    · rw [Real.norm_eq_abs]
      exact neg_bound (hq x i) (hq x j)
  have hp' (i j : I) :
      w i * w j * (∫ x, neg (q x i * q x j) ∂μ) ≤ w i * w j * D := by
    rcases (hw i).eq_or_lt with h | h
    · simp [← h]
    rcases (hw j).eq_or_lt with h' | h'
    · simp [← h']
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg h.le h'.le)
    by_cases hij : i = j
    · subst j
      have hzero (x : Ω) : neg (q x i * q x i) = 0 :=
        max_eq_left (neg_nonpos.mpr (mul_self_nonneg _))
      simpa only [hzero, integral_zero] using hD
    · exact hp i j hij h h'
  let g (i j : I) (x : Ω) := w i * w j * neg (q x i * q x j)
  have hg (i j : I) : Integrable (g i j) μ := (hn i j).const_mul _
  have hi (i : I) : Integrable (fun x => ∑ j, g i j x) μ :=
    integrable_finsetSum _ fun j _ => hg i j
  apply int_le_sqrt hl hl2
  calc
    _ ≤ ∫ x, 2 * (∑ i, ∑ j, g i j x) ∂μ :=
      integral_mono hl2 ((integrable_finsetSum _ fun i _ => hi i).const_mul 2)
        (fun x => loss_sq hw (q x))
    _ = 2 * (∑ i, ∑ j, w i * w j * (∫ x, neg (q x i * q x j) ∂μ)) := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hg i j)]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ ≤ 2 * (∑ i, ∑ j, w i * w j * D) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        hp' i j
    _ = 2 * D := by simp only [← Finset.sum_mul, ← Finset.mul_sum, hs, mul_one, one_mul]

/-- The integrated finite tree inequality. A label which terminates early
can continue by deterministic singleton transitions. -/
theorem expected_tree (N : ℕ) (w : ℕ → I → ℝ) (p : ℕ → I → I → ℝ)
    (q : ℕ → Ω → I → ℝ) (root : Ω → ℝ)
    (hw : ∀ k i, 0 ≤ w k i) (hs : ∀ k, ∑ i, w k i = 1)
    (hp : ∀ k j i, 0 ≤ p k j i) (ht : ∀ k j, ∑ i, p k j i = 1)
    (hpush : ∀ k < N, ∀ i, ∑ j, w (k+1) j * p k j i = w k i)
    (havg : ∀ k < N, ∀ x j, avg (p k j) (q k x) = q (k+1) x j)
    (hstart : ∀ x i, |q 0 x i| = 1) (hend : ∀ x i, q N x i = root x)
    (hm : ∀ k i, Measurable (fun x => q k x i))
    (hq : ∀ k x i, |q k x i| ≤ 1)
    (D : ℕ → I → ℝ) (hD : ∀ k j, 0 ≤ D k j)
    (hpair : ∀ k < N, ∀ j i u, i ≠ u →
      0 < p k j i → 0 < p k j u →
      (∫ x, neg (q k x i * q k x u) ∂μ) ≤ D k j) :
    (∫ x, 1 - |root x| ∂μ) ≤
      ∑ k ∈ Finset.range N, ∑ j, w (k+1) j * Real.sqrt (2 * D k j) := by
  let g (k : ℕ) (j : I) (x : Ω) := w (k+1) j * loss (p k j) (q k x)
  have heq : (fun x => 1 - |root x|) =
      fun x => ∑ k ∈ Finset.range N, ∑ j, g k j x := by
    funext x
    unfold g
    rw [telescope N w (fun k => q k x) p hpush (fun k hk j => havg k hk x j)]
    simp only [mag, hstart, hend, mul_one, ← Finset.sum_mul, hs, one_mul]
  have hg (k : ℕ) (j : I) : Integrable (g k j) μ :=
    (integrable_loss (μ := μ) (hp k j) (ht k j) (hm k) (hq k)).const_mul _
  rw [heq, integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun j _ => hg k j))]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [integral_finsetSum _ (fun j _ => hg k j)]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold g
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (expected_loss (hp k j) (ht k j) (hm k) (hq k) (hD k j)
      (hpair k (Finset.mem_range.mp hk) j)) (hw _ _)

/-- Passing from an expected magnitude deficit to a second-moment bound. -/
theorem overlap_square {q : Ω → ℝ} (hm : Measurable q) (hq : ∀ x, |q x| ≤ 1)
    {e : ℝ} (he : (∫ x, 1 - |q x| ∂μ) ≤ e) :
    max 0 (1-e) ^ 2 ≤ ∫ x, q x ^ 2 ∂μ := by
  have hi : Integrable (fun x => |q x|) μ := by
    apply (integrable_const (1 : ℝ)).mono'
      (show Measurable (fun x => |q x|) by fun_prop).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by simpa using hq x
  have hi2 : Integrable (fun x => |q x| ^ 2) μ := by
    simp only [sq]
    apply hi.mul_bdd hi.aestronglyMeasurable (c := 1)
    exact Filter.Eventually.of_forall fun x => by simpa using hq x
  rw [integral_sub (integrable_const _) hi, integral_const] at he
  simp only [probReal_univ, one_smul] at he
  have hs : (∫ x, |q x| ∂μ) ≤ Real.sqrt (∫ x, q x ^ 2 ∂μ) :=
    int_le_sqrt hi hi2 (by simp only [sq_abs, le_refl])
  have hnn : 0 ≤ (∫ x, q x ^ 2 ∂μ) := integral_nonneg fun x => sq_nonneg _
  have hb : max 0 (1-e) ≤ Real.sqrt (∫ x, q x ^ 2 ∂μ) :=
    max_le (Real.sqrt_nonneg _) ((show 1-e ≤ ∫ x, |q x| ∂μ by linarith).trans hs)
  exact (sq_le_sq₀ (le_max_left _ _) (Real.sqrt_nonneg _)).mpr hb
    |>.trans_eq (Real.sq_sqrt hnn)

/-- The two-point deficit satisfies a triangle inequality for Ising
replica products. In fact all entries can range over [-1,1]. -/
theorem sign_triangle {u v z : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hz : |z| ≤ 1) :
    1 - u*v ≤ (1-u*z) + (1-v*z) := by
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
  have h₁ : 0 ≤ (1+z)*(1-u)*(1-v) := mul_nonneg
    (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h₂ : 0 ≤ (1-z)*(1+u)*(1+v) := mul_nonneg
    (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

def mean (a : I → ℝ) : ℝ := (Fintype.card I : ℝ)⁻¹ * ∑ i, a i

/-- The same estimate applies to the cycle and the dyadic leaves.
The symmetry hypothesis acts on two-point expectations only. -/
theorem transitive_pairs (q : Ω → I → ℝ)
    (hm : ∀ i, Measurable (fun x => q x i)) (hq : ∀ x i, |q x i| ≤ 1)
    (hsym : ∀ i j, ∃ e : Equiv.Perm I, ∀ k,
      (∫ x, q x i * q x k ∂μ) = ∫ x, q x j * q x (e k) ∂μ)
    (i j : I) :
    1 - (∫ x, q x i * q x j ∂μ) ≤ 2 * (1 - ∫ x, mean (q x) ^ 2 ∂μ) := by
  let : Nonempty I := ⟨i⟩
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have hb (x : Ω) : |mean (q x)| ≤ 1 := by
    have h : ∑ k, |q x k| ≤ (Fintype.card I : ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => hq x k)
    rw [mean, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹)]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans h)
      (by positivity)).trans_eq (inv_mul_cancel₀ hn)
  have hp (a b : I) : Integrable (fun x => q x a * q x b) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hq x b)).trans (hq x a)
  have hr (a : I) : Integrable (fun x => q x a * mean (q x)) μ := by
    simp only [mean, mul_left_comm (q _ a) (Fintype.card I : ℝ)⁻¹, Finset.mul_sum]
    exact integrable_finsetSum _ fun b _ => (hp a b).const_mul _
  have hs (a b : I) : (∫ x, q x a * mean (q x) ∂μ) = ∫ x, q x b * mean (q x) ∂μ := by
    obtain ⟨e, he⟩ := hsym a b
    simp only [mean, mul_left_comm (q _ _) (Fintype.card I : ℝ)⁻¹, Finset.mul_sum]
    rw [integral_finsetSum _ (fun k _ => (hp a k).const_mul _),
        integral_finsetSum _ (fun k _ => (hp b k).const_mul _)]
    simp only [integral_const_mul, he]
    exact Equiv.sum_comp e (fun k =>
      (Fintype.card I : ℝ)⁻¹ * ∫ x, q x b * q x k ∂μ)
  have heq (a : I) : (∫ x, mean (q x) ^ 2 ∂μ) = ∫ x, q x a * mean (q x) ∂μ := by
    have he (x : Ω) : mean (q x) ^ 2 =
        (Fintype.card I : ℝ)⁻¹ * ∑ k, q x k * mean (q x) := by
      rw [sq, ← Finset.sum_mul, ← mul_assoc]
      rfl
    simp only [he]
    rw [integral_const_mul, integral_finsetSum _ (fun k _ => hr k)]
    simp only [fun k => hs k a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hdiff (a : I) : Integrable (fun x => 1 - q x a * mean (q x)) μ :=
    (integrable_const (1 : ℝ)).sub (hr a)
  have h : (∫ x, 1 - q x i * q x j ∂μ) ≤
      ∫ x, (1 - q x i * mean (q x)) + (1 - q x j * mean (q x)) ∂μ :=
    integral_mono ((integrable_const (1 : ℝ)).sub (hp i j))
      ((hdiff i).add (hdiff j))
      (fun x => sign_triangle (hq x i) (hq x j) (hb x))
  rw [integral_add (hdiff i) (hdiff j),
    integral_sub (integrable_const _) (hp i j), integral_sub (integrable_const _) (hr i),
    integral_sub (integrable_const _) (hr j), integral_const, ← heq i, ← heq j] at h
  simp only [probReal_univ, one_smul] at h
  linarith

end Expectation

/-- A deterministic site can be chosen from a prescribed middle half
when the mean of numbers bounded above by one is at least 3/4. -/
theorem middle_site (f : I → ℝ) (M : Finset I) (hM : M.Nonempty)
    (hf : ∀ i, f i ≤ 1) (hcard : (Fintype.card I : ℝ) ≤ 2 * (M.card : ℝ))
    (havg : 3 * (Fintype.card I : ℝ) ≤ 4 * ∑ i, f i) :
    ∃ i ∈ M, (1 : ℝ) / 2 ≤ f i := by
  classical
  by_contra! h
  let a (i : I) : ℝ := if i ∈ M then 1/2 else 0
  have ha : ∑ i, a i = (M.card : ℝ) * (1/2) := by
    simp [a]
  have hh (i : I) (hi : i ∈ M) : f i < 1 - a i := by
    simp only [a, ite_eq_left hi]
    linarith [h i hi]
  have hlt : ∑ i, f i < ∑ i, (1 - a i) := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i ∈ M
      · exact (hh i hi).le
      · simpa only [a, ite_eq_right hi, sub_zero] using hf i
    · obtain ⟨i, hi⟩ := hM
      exact ⟨i, Finset.mem_univ i, hh i hi⟩
  rw [Finset.sum_sub_distrib, ha, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  linarith

/-- Coordinates are zero-based. Translating the chosen site to zero
produces the half-open interval [-i, L-i). -/
theorem translated_nesting {L L' i i' : ℕ} (hg : 4*L ≤ L')
    (h₁ : L ≤ 4*i) (h₂ : 4*i < 3*L)
    (h₃ : L' ≤ 4*i') (h₄ : 4*i' < 3*L') :
    i ≤ i' ∧ L-i ≤ L'-i' := by
  omega

def line (i j : ℕ) := (i-j) + (j-i)

def period (L i j : ℕ) := min (line i j) (L - line i j)

theorem period_triangle {L i j k : ℕ} (hi : i < L) (hj : j < L) (hk : k < L) :
    period L i k ≤ period L i j + period L j k := by
  unfold period line
  omega

/-- Comparing two pairs whose endpoints lie in the same small blocks. -/
theorem period_transfer {L i j u v x r : ℕ} (hi : i < L) (hj : j < L)
    (hu : u < L) (hv : v < L) (hiu : line u i ≤ 2*x) (hjv : line j v ≤ 2*x)
    (hij : period L i j ≤ r) : period L u v ≤ r + 4*x := by
  have h₁ : period L u i ≤ 2*x := (min_le_left _ _).trans hiu
  have h₂ : period L j v ≤ 2*x := (min_le_left _ _).trans hjv
  have h₃ := period_triangle hu hi hv
  have h₄ := period_triangle hi hj hv
  omega

end
end BlockLoss
