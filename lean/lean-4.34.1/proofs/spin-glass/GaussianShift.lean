module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Finite Gaussian pair comparison

The pointwise inequality `eq:shift` needs no probability
space for the fields and no scalar product. The two label spaces may differ,
and the interaction table may be any real matrix. We allow zero prior masses.
-/

open Real

namespace GaussianShift

variable {U V : Type*} [Fintype U] [Fintype V]

private theorem sum_quot (f : U → ℝ) (x : ℝ) :
    (∑ u, f u) / x = ∑ u, f u / x := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

noncomputable def partition (p f : U → ℝ) : ℝ := ∑ u, p u * exp (f u)

theorem partition_pos_aux {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (h₁ : ∑ u, p u ≠ 0)
    (f : U → ℝ) : 0 < partition p f := by
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
  exact Finset.sum_pos' (fun z _ => mul_nonneg (hp z) (exp_pos _).le)
    ⟨u, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hp u) (Ne.symm hu)) (exp_pos _)⟩

theorem partition_pos {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (h₁ : ∑ u, p u = 1)
    (f : U → ℝ) : 0 < partition p f :=
  partition_pos_aux hp (by rw [h₁]; exact one_ne_zero) f

/-- Log convexity by weighted AM-GM on the normalized exponentials. -/
theorem log_partition_convex {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (h₁ : ∑ u, p u = 1)
    (f g : U → ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s = 1) :
    log (partition p (fun u => t * f u + s * g u)) ≤
      t * log (partition p f) + s * log (partition p g) := by
  have hf := partition_pos hp h₁ f
  have hg := partition_pos hp h₁ g
  let c := t * log (partition p f) + s * log (partition p g)
  have h : partition p (fun u => t * f u + s * g u) / exp c ≤ 1 := by
    unfold partition
    rw [sum_quot]
    calc
      _ ≤ ∑ u, (t * (p u * exp (f u) / partition p f) +
                  s * (p u * exp (g u) / partition p g)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have he : exp (t * (f u - log (partition p f)) +
                       s * (g u - log (partition p g))) ≤
            t * exp (f u - log (partition p f)) +
            s * exp (g u - log (partition p g)) :=
          convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ht hs hts
        rw [show t * (f u - log (partition p f)) + s * (g u - log (partition p g))
          = t * f u + s * g u - c by unfold c; ring,
          exp_sub, exp_sub, exp_sub, exp_log hf, exp_log hg] at he
        convert mul_le_mul_of_nonneg_left he (hp u) using 1 <;> ring
      _ = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← sum_quot, ← sum_quot]
        change t * (partition p f / partition p f) + s * (partition p g / partition p g) = 1
        rw [div_self hf.ne', div_self hg.ne', mul_one, mul_one, hts]
  rw [div_le_iff₀ (exp_pos _), one_mul] at h
  have h' := log_le_log (partition_pos hp h₁ _) h
  rw [log_exp] at h'
  exact h'

/-- Integrate the pointwise comparison by summing over the second prior. -/
theorem sum_ratio_le_one (w d L : V → ℝ) (B : V → V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hw₁ : ∑ v, w v ≠ 0)
    (hd : ∀ v, 0 < d v) (hB : ∀ v z, d v * exp (L z) ≤ B v z * exp (L v)) :
    (∑ v, w v * (d v / (∑ z, w z * B v z))) ≤ 1 := by
  have hp := partition_pos_aux hw hw₁ L
  have h v : d v * partition w L ≤ (∑ z, w z * B v z) * exp (L v) := by
    unfold partition
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    convert mul_le_mul_of_nonneg_left (hB v z) (hw z) using 1 <;> ring
  calc
    _ ≤ ∑ v, w v * exp (L v) / partition w L := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hpos : 0 < ∑ z, w z * B v z := by
        exact pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos (hd v) hp) (h v)) (exp_pos _).le
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hpos hp).2
      convert mul_le_mul_of_nonneg_left (h v) (hw v) using 1 <;> ring
    _ = 1 := by
      rw [← sum_quot]
      exact div_self hp.ne'

/-- The cross partition. On the diagonal the total coefficient of `q u v`
is `k - a`. A fixed log weight is allowed in every row. -/
noncomputable def cross (p f : U → ℝ) (q : U → V → ℝ) (k a : ℝ) (v z : V) : ℝ :=
  partition p (fun u => f u + k * q u v - a * q u z)

omit [Fintype V] in
theorem cross_pos {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (h₁ : ∑ u, p u = 1)
    (f : U → ℝ) (q : U → V → ℝ) (k a : ℝ) (v z : V) : 0 < cross p f q k a v z :=
  partition_pos hp h₁ _

omit [Fintype V] in
/-- Weighted AM-GM gives a row comparison with the same log weight at all columns. -/
theorem cross_compare {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (h₁ : ∑ u, p u = 1)
    (f : U → ℝ) (q : U → V → ℝ) {k a : ℝ} (ha : 0 ≤ a) (hak : a < k)
    (v z : V) :
    let B := cross p f q k a
    let L := fun x => -(a / (k-a)) * log (B x x)
    B v v * exp (L z) ≤ B v z * exp (L v) := by
  intro B L
  have hk : 0 < k := ha.trans_lt hak
  have hd : 0 < k - a := sub_pos.mpr hak
  let b := fun (x y : V) (u : U) => f u + k * q u x - a * q u y
  have he : (fun u => (k - a) / k * b v z u + a / k * b z z u) = b v v := by
    funext u
    dsimp [b]
    field_simp
    ring
  have hx := log_partition_convex hp h₁ (b v z) (b z z)
    (div_nonneg hd.le hk.le) (div_nonneg ha hk.le)
    (by rw [← add_div, sub_add_cancel, div_self hk.ne'])
  rw [he] at hx
  change log (B v v) ≤ (k - a) / k * log (B v z) + a / k * log (B z z) at hx
  have hlog : log (B v v) + L z ≤ log (B v z) + L v := by
    dsimp only [L]
    field_simp at hx ⊢
    linarith
  have h := exp_le_exp.mpr hlog
  have hv : 0 < B v v := cross_pos hp h₁ _ _ _ _ _ _
  have hvz : 0 < B v z := cross_pos hp h₁ _ _ _ _ _ _
  rw [exp_add, exp_add, exp_log hv, exp_log hvz] at h
  exact h

/-- Pointwise inequality `eq:shift`, with any nonzero second marginal. -/
theorem shifted_sum_le_one {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hp₁ : ∑ u, p u = 1)
    (hw : ∀ v, 0 ≤ w v) (hw₁ : ∑ v, w v ≠ 0)
    (f : U → ℝ) (q : U → V → ℝ) {k a : ℝ} (ha : 0 ≤ a) (hak : a < k) :
    let B := cross p f q k a
    (∑ v, w v * (B v v / (∑ z, w z * B v z))) ≤ 1 := by
  intro B
  exact sum_ratio_le_one w (fun v => B v v) (fun v => -(a / (k-a)) * log (B v v)) B
    hw hw₁ (fun v => cross_pos hp hp₁ _ _ _ _ _ _) (cross_compare hp hp₁ f q ha hak)

/-- Unnormalized mass of the second label `z` after shifting the first field
in the direction indexed by `v`. The exponent contains the shift already
multiplied by the field strength, so in the Gaussian application `k = λ s²`. -/
noncomputable def mass (p X : U → ℝ) (w Y : V → ℝ) (q : U → V → ℝ)
    (lam k a : ℝ) (v z : V) : ℝ :=
  ∑ u, p u * w z * exp (lam * X u + lam * Y z + k * q u v - a * q u z)

omit [Fintype V] in
theorem mass_eq (p X : U → ℝ) (w Y : V → ℝ) (q : U → V → ℝ)
    (lam k a : ℝ) (v z : V) :
    mass p X w Y q lam k a v z =
      (w z * exp (lam * Y z)) * cross p (fun u => lam * X u) q k a v z := by
  unfold mass cross partition
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [show lam * X u + lam * Y z + k * q u v - a * q u z =
    lam * Y z + (lam * X u + k * q u v - a * q u z) by ring, exp_add]
  ring

/-- Every row denominator is strictly positive, even for a row indexed by a
zero-mass label. -/
theorem row_pos {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hp₁ : ∑ u, p u = 1)
    (hw : ∀ v, 0 ≤ w v) (hw₁ : ∑ v, w v = 1)
    (X : U → ℝ) (Y : V → ℝ) (q : U → V → ℝ) (lam k a : ℝ) (v : V) :
    0 < ∑ z, mass p X w Y q lam k a v z := by
  simp only [mass_eq]
  obtain ⟨z, hz, hzw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ z, w z ≠ 0 by rw [hw₁]; exact one_ne_zero)
  have h := cross_pos hp hp₁ (fun u => lam * X u) q k a v
  exact Finset.sum_pos'
    (fun y _ => mul_nonneg (mul_nonneg (hw y) (exp_pos _).le) (h y).le)
    ⟨z, hz, mul_pos (mul_pos (lt_of_le_of_ne (hw z) (Ne.symm hzw)) (exp_pos _)) (h z)⟩

/-- The full `eq:shift` estimate with the two original probability masses, before
tilting either prior. Each diagonal term uses its own row denominator. -/
theorem gaussian_shift {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hp₁ : ∑ u, p u = 1)
    (hw : ∀ v, 0 ≤ w v) (hw₁ : ∑ v, w v = 1)
    (X : U → ℝ) (Y : V → ℝ) (q : U → V → ℝ) (lam : ℝ)
    {k a : ℝ} (ha : 0 ≤ a) (hak : a < k) :
    (∑ v, mass p X w Y q lam k a v v / (∑ z, mass p X w Y q lam k a v z)) ≤ 1 := by
  let W := fun v => w v * exp (lam * Y v)
  have hW : ∀ v, 0 ≤ W v := fun v => mul_nonneg (hw v) (exp_pos _).le
  have hW₁ : ∑ v, W v ≠ 0 := (partition_pos hw hw₁ (fun v => lam * Y v)).ne'
  have h := shifted_sum_le_one hp hp₁ hW hW₁ (fun u => lam * X u) q ha hak
  simp only [mass_eq, mul_div_assoc]
  exact h

/-! ## The exchange signs in `eq:signs` -/

/-- Symmetrizing two finite sums under the exchange `(v,z) ↦ (z,v)`. -/
private theorem exchange_nonpos (F : V → V → ℝ)
    (h : ∀ v z, F v z + F z v ≤ 0) : ∑ v, ∑ z, F v z ≤ 0 := by
  have hsym : ∑ v, ∑ z, (F v z + F z v) ≤ 0 :=
    Finset.sum_nonpos fun v _ => Finset.sum_nonpos fun z _ => h v z
  have heq : ∑ v, ∑ z, F z v = ∑ v, ∑ z, F v z := Finset.sum_comm
  simp only [Finset.sum_add_distrib, heq] at hsym
  linarith

/-- Positivity of the joint normalizing factor used in both pairings. -/
theorem pair_partition_pos {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hp₁ : ∑ u, p u = 1)
    (hw : ∀ v, 0 ≤ w v) (hw₁ : ∑ v, w v = 1)
    (q : U → V → ℝ) (a : ℝ) :
    0 < ∑ u, ∑ v, p u * w v * exp (-a * q u v) := by
  obtain ⟨u, hu, hpu⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ u, p u ≠ 0 by rw [hp₁]; exact one_ne_zero)
  simp only [mul_assoc, ← Finset.mul_sum]
  have h x := partition_pos hw hw₁ (fun v => -a * q x v)
  exact Finset.sum_pos' (fun x _ => mul_nonneg (hp x) (h x).le)
    ⟨u, hu, mul_pos (lt_of_le_of_ne (hp u) (Ne.symm hpu)) (h u)⟩

/-- The expectation of `H(q+q') D` for two independent tilted pairs.
Here `D` is the difference of the two possible sums of overlaps. -/
noncomputable def pairMean (p : U → ℝ) (w : V → ℝ) (q : U → V → ℝ)
    (a : ℝ) (H : ℝ → ℝ) : ℝ :=
  let b := fun u v => p u * w v * exp (-a * q u v)
  let Z := ∑ u, ∑ v, b u v
  ∑ u, ∑ r, ∑ v, ∑ z, (b u v / Z) * (b r z / Z) * H (q u v + q r z) *
    ((q u v + q r z) - (q u z + q r v))

/-- Any antitone total weight on the possible sums suffices. -/
theorem pairMean_nonpos {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hw : ∀ v, 0 ≤ w v)
    (q : U → V → ℝ) (a : ℝ) (H : ℝ → ℝ)
    (hm : ∀ u r v z, q u v + q r z ≤ q u z + q r v →
      exp (-a * (q u z + q r v)) * H (q u z + q r v) ≤
      exp (-a * (q u v + q r z)) * H (q u v + q r z)) :
    pairMean p w q a H ≤ 0 := by
  unfold pairMean
  let b := fun u v => p u * w v * exp (-a * q u v)
  let Z := ∑ u, ∑ v, b u v
  refine Finset.sum_nonpos fun u _ => Finset.sum_nonpos fun r _ => ?_
  refine exchange_nonpos _ fun v z => ?_
  let T := fun x y => q u x + q r y
  let F := fun t => exp (-a * t) * H t
  have hn : (F (T v z) - F (T z v)) * (T v z - T z v) ≤ 0 := by
    rcases le_total (T v z) (T z v) with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm u r v z h)) (sub_nonpos.mpr h)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm u r z v h)) (sub_nonneg.mpr h)
  have hc : 0 ≤ p u * w v * (p r * w z) / Z ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (hp _) (hw _)) (mul_nonneg (hp _) (hw _))) (sq_nonneg _)
  refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos hc hn)
  change b u v / Z * (b r z / Z) * H (T v z) * (T v z - T z v) +
    b u z / Z * (b r v / Z) * H (T z v) * (T z v - T v z) = _
  dsimp only [F, b, T]
  rw [mul_add (-a), mul_add (-a), exp_add, exp_add]
  ring

/-- First exchange sign, with no bound on the overlaps. -/
theorem first_sign {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hw : ∀ v, 0 ≤ w v)
    (q : U → V → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    pairMean p w q a (fun _ => 1) ≤ 0 := by
  refine pairMean_nonpos hp hw q a _ fun u r v z h => ?_
  simp only [mul_one]
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha))

/-- Second exchange sign. An upper bound `q ≤ 1` suffices. -/
theorem second_sign {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hw : ∀ v, 0 ≤ w v)
    (q : U → V → ℝ) (hq : ∀ u v, q u v ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    pairMean p w q a (fun t => 2 - t) ≤ 0 := by
  refine pairMean_nonpos hp hw q a _ fun u r v z h => ?_
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha)))
    (sub_le_sub_left h 2) (by linarith [hq u z, hq r v]) (exp_pos _).le

end GaussianShift
