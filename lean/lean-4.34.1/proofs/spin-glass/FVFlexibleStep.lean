module

public import FVRectangle
@[expose] public section

/-! # Loss estimate for two independently chosen scales

The target child length x may be any real number between 1 and the
parent length n. The separation radius r is any positive number. We
count near pairs using r+x, so even r much smaller than x is allowed.
-/

namespace FVFlexible
open Real MeasureTheory ChainOrder Scales FVScale FVNear BlockLoss
noncomputable section

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  {μ : Measure A} [IsProbabilityMeasure μ] {X : A → ℕ → ℝ}
  {L s n : ℕ} {β σ τ C x r : ℝ}

def splitLoss (x : ℝ) (s n : ℕ) (f : ℕ → ℝ) :=
  let b := ⌈(n:ℝ) / x⌉₊
  (∑ i : Fin b, wt n b i * |meanOn f (s + off n b i) (len n b i)|) - |meanOn f s n|

def error (β σ τ C x r N : ℝ) :=
  D (τ * (β * N^(-σ)) * (x/4)) + 4*C*x^2 * (β * r^(-σ))^3

private theorem far {u v : ℕ} (hn : 0 < n) (hb : 0 < β) (ht : 0 < τ) (hc : 0 < C)
    (hx : 0 < x) (hr : 0 < r)
    (hu : x/4 ≤ u) (hv : x/4 ≤ v) (hu' : (u:ℝ) ≤ 2*x) (hv' : (v:ℝ) ≤ 2*x) :
    D (τ * (β * (n:ℝ)^(-σ)) * √((u:ℝ)*v)) + C * ((u:ℝ)*v) * (β * r^(-σ))^3 ≤
      error β σ τ C x r n := by
  refine add_le_add (D_antitone (by positivity) ?_) (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · refine mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ?_) (by positivity)
    rw [sq]
    exact mul_le_mul hu hv (by positivity) (by positivity)
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul hu' hv' (by positivity) (by positivity)) hc.le).trans_eq ?_
    ring

/-- A single parent step. Use y = max x r or y = x+r for the near-pair count. -/
theorem step {y : ℝ} (hp : FVStep.Pairs μ X β σ τ C L)
    (hx : ∀ ω i, i < L → |X ω i| = 1)
    (hb : 0 < β) (ht : 0 < τ) (hc : 0 < C) (hn : 0 < n) (he : s+n ≤ L)
    (hx₁ : 1 ≤ x) (hxn : x ≤ n) (hr : 0 < r) (hxy : x ≤ y) (hry : r ≤ y) :
    (∫ w, splitLoss x s n (X w) ∂μ) ≤ √(2 * (error β σ τ C x r n + 16 * (y/n))) := by
  let b := ⌈(n:ℝ)/x⌉₊
  let q (w : A) (i : Fin b) := meanOn (X w) (s + off n b i) (len n b i)
  have H (i) := child_size hx₁ hxn hn (show b = ⌈(n:ℝ)/x⌉₊ by rfl) (is_child n b i)
  have hq (w : A) (i : Fin b) : |q w i| ≤ 1 :=
    mean_bound hx ((inside s n b i).trans he) (H i).2.2.1 w
  let P := penalty s n b y
  let c := error β σ τ C x r n
  have hc' : 0 ≤ c := add_nonneg (D_nonneg _) (by positivity)
  have ho (i j : Fin b) (hij : i < j) :
      (∫ w, neg (q w i * q w j) ∂μ) ≤ c + P i j := by
    by_cases h : P i j < 1
    · have hu := (H i).2.2.2
      have hv := (H j).2.2.2
      obtain ⟨hl,hh⟩ := separate hij (by linarith [hu.2]) (by linarith [hv.2]) h
      rw [← finish] at hl hh
      have hl' := (add_le_add_right hry _).trans hl
      have hh' := (add_le_add_right hry _).trans hh
      exact (hp he (Nat.le_add_right s _) (consecutive s n b hij) (inside s n b j)
        (H i).2.2.1 (H j).2.2.1 hr hl' hh').trans
        ((far hn hb ht hc (by linarith : 0 < x) hr hu.1 hv.1 hu.2 hv.2).trans
          (le_add_of_nonneg_right (penalty_nn _ _ _ _ _ _)))
    · refine (integral_mono (μ := μ) Integrable.of_finite (integrable_const (1:ℝ))
        (fun w => max_le zero_le_one ((neg_le_abs _).trans ?_))).trans ?_
      · rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hq w j)).trans (hq w i)
      · simpa using (le_of_not_gt h).trans (le_add_of_nonneg_left hc')
  have hall (i j : Fin b) :
      (∫ w, neg (q w i * q w j) ∂μ) ≤ c + P i j + P j i := by
    have hi : 0 ≤ P i j := penalty_nn _ _ _ _ _ _
    have hj : 0 ≤ P j i := penalty_nn _ _ _ _ _ _
    rcases lt_trichotomy i j with h | h | h
    · exact (ho i j h).trans (le_add_of_nonneg_right hj)
    · subst j
      have h0 (a : ℝ) : neg (a * a) = 0 := max_eq_left (neg_nonpos.mpr (mul_self_nonneg a))
      simp only [h0, integral_zero]
      linarith
    · simp only [mul_comm (q _ i)]
      linarith [ho j i h]
  have hw (w : A) : splitLoss x s n (X w) = loss (wt n b) (q w) := by
    have h : avg (wt n b) (q w) = meanOn (X w) s n :=
      weighted_mean _ _ _ (H 0).1 (H 0).2.1
    rw [loss,h]
    rfl
  simp_rw [hw]
  have hh := FVLoss.loss_bound (w := wt n b) (fun _ => by unfold wt; positivity)
    (weights hn (H 0).1) (row s hn (hr.le.trans hry)) hall
  simpa only [← mul_assoc, show (2:ℝ)*8 = 16 by norm_num] using hh

end
end FVFlexible
