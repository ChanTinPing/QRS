module

public import FVTerminalEdge
@[expose] public section

/-!
# The cost of restoring a finite family of bonds

We compare two finite probabilities by their symmetrized entropy.
An elementary exponential inequality suffices and also covers zero
prior weights. No exponential moment of the disorder enters the proof.
-/

namespace FVTail
open MeasureTheory Real Covariance
noncomputable section

variable {S : Type} [Fintype S] {p : S → ℝ}

/-- An affine upper bound for the change of an event probability. -/
private theorem positive_part {p q r : ℝ} (hp : 0 ≤ p) (hq : p ≤ q)
    (hr : p = q * exp (-r)) (a : ℝ) :
    2*a*(q-p) ≤ (q+p)*a^2 + (q-p)*r := by
  have hq' := hp.trans hq
  by_cases h : q = 0
  · have := le_antisymm hq (h.le.trans hp)
    subst p
    simp [h]
  have ht : q-p ≤ q*r := by
    have h' := mul_le_mul_of_nonneg_left (add_one_le_exp (-r)) hq'
    rw [← hr] at h'
    linarith
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hq' (Ne.symm h))
  nlinarith only [sq_nonneg (q*a - (q-p)),
    mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hq),
    mul_nonneg (mul_nonneg hq' hp) (sq_nonneg a)]

private theorem scalar {p q r f a : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : q = p * exp r) (hf : 0 ≤ f) (hf' : f ≤ 1) (ha : 0 ≤ a) :
    4*a*(q*f-p*f) - 2*a*(q-p) ≤ (q+p)*a^2 + (q-p)*r := by
  rcases le_total p q with h | h
  · have hh : p = q * exp (-r) := by rw [hr, mul_assoc, ← exp_add]; simp
    apply le_trans _ (positive_part hp h hh a)
    nlinarith only [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr h)) (sub_nonneg.mpr hf')]
  · have hh : q = p * exp (- -r) := by rwa [neg_neg]
    have hl := positive_part hq h hh a
    nlinarith only [hl, mul_nonneg (mul_nonneg ha (sub_nonneg.mpr h)) hf]

theorem law_nonneg (hp : ∀ s, 0 ≤ p s) (T : S → ℝ) (a : ℝ) (s : S) :
    0 ≤ law p T a s := by
  refine div_nonneg (mul_nonneg (hp s) (exp_pos _).le) ?_
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (exp_pos _).le

theorem event_cost (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1) (T : S → ℝ)
    {f : S → ℝ} (hf : ∀ s, 0 ≤ f s) (hf' : ∀ s, f s ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    4*a*(mean (law p T 1) f - mean p f) ≤ 2*a^2 + mean (law p T 1) T - mean p T := by
  have hn : ∑ s, p s ≠ 0 := ht.trans_ne one_ne_zero
  let Z := Covariance.norm p T 1
  let q := law p T 1
  have hZ : 0 < Z := norm_pos hp hn T 1
  have hq : ∑ s, q s = 1 := law_total hp hn T 1
  have hr (s : S) : q s = p s * exp (T s - log Z) := by
    rw [exp_sub, exp_log hZ, ← mul_div_assoc]
    simp only [q,law,ray,one_mul,Z]
  have h (s : S) :
      4*a*(q s*f s-p s*f s) - 2*a*(q s-p s) ≤
      (q s+p s)*a^2 + (q s*T s-p s*T s) - (q s-p s)*log Z := by
    exact (scalar (hp s) (law_nonneg hp T 1 s) (hr s) (hf s) (hf' s) ha).trans_eq (by ring)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun s _ => h s)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hq, ht] at hs
  change 4*a*(mean q f - mean p f) ≤ 2*a^2 + mean q T - mean p T
  unfold mean
  linarith

theorem mean_bound (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1) {b : S → ℝ}
    (hb : ∀ s, |b s| = 1) : |mean p b| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, hb, mul_one, abs_of_nonneg (hp _), ht, le_refl]

theorem response (hp : ∀ s, 0 ≤ p s) (hn : ∑ s, p s ≠ 0) {b : S → ℝ}
    (hb : ∀ s, |b s| = 1) (t : ℝ) :
    |mean (law p b t) b - mean (law p b 0) b| ≤ |t| := by
  have hd (x : ℝ) : ‖cov (law p b x) b b‖ ≤ 1 := by
    have hu := law_total hp hn b x
    have h := mean_bound (law_nonneg hp b x) hu hb
    have hs : mean (law p b x) (fun i => b i * b i) = 1 := by
      have h' (s : S) : b s * b s = 1 := by rw [← sq, ← sq_abs, hb, one_pow]
      simp only [mean, h', mul_one, hu]
    rw [Real.norm_eq_abs, cov, hs, abs_le]
    have h₂ := (sq_le_one_iff_abs_le_one _).mpr h
    constructor <;> nlinarith
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (mean_diff hp hn b b x).hasDerivWithinAt)
    (fun x _ => hd x) (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
  simpa only [Real.norm_eq_abs,one_mul,sub_zero] using h

end
end FVTail
