module

public import ChainOrder
@[expose] public section

/-!
# Counting pairs too near for replacement

For a fixed child, intervals to its right that violate separation
are contained in one of two short windows. Cutting the antiderivative
of length to a window avoids integer rounding at its endpoints.
-/
namespace FVNear
open ChainOrder
noncomputable section

variable {n b s : ℕ} {r : ℝ}

def clip (u v x : ℝ) := min v (max u x)

theorem clip_mono (u v : ℝ) : Monotone (clip u v) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

def start (s n b j : ℕ) : ℝ := ((s + off n b j : ℕ) : ℝ)

theorem finish (s n b j : ℕ) :
    start s n b j + len n b j = start s n b (j+1) := by
  unfold start
  have h : off n b j ≤ off n b (j+1) :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_succ _))
      (min_le_min (Nat.le_succ _) le_rfl)
  exact_mod_cast (show s + off n b j + len n b j = s + off n b (j+1) by
    rw [add_assoc, len, Nat.add_sub_of_le h])

def window (s n b : ℕ) (u v : ℝ) (j : Fin b) :=
  if u ≤ start s n b j ∧ start s n b (j+1) ≤ v then (1 : ℝ) else 0

theorem window_nn (s n b : ℕ) (u v : ℝ) (j : Fin b) : 0 ≤ window s n b u v j := by
  unfold window
  split <;> norm_num

theorem mass (s : ℕ) (hn : 0 < n) (b : ℕ) {u v : ℝ} (huv : u ≤ v) :
    (∑ j : Fin b, wt n b j * window s n b u v j) ≤ (v-u) / n := by
  let f (j : ℕ) := clip u v (start s n b j)
  have h (j : Fin b) : (len n b j : ℝ) * window s n b u v j ≤ f (j.val+1) - f j := by
    have he := finish s n b j
    have hl : start s n b j ≤ start s n b (j.val+1) := by
      rw [← he]
      exact le_add_of_nonneg_right (by positivity)
    unfold window
    split
    · rename_i hp
      rw [mul_one]
      have ha : f j = start s n b j := by
        unfold f clip
        rw [max_eq_right hp.1, min_eq_right (hl.trans hp.2)]
      have hb : f (j.val+1) = start s n b (j.val+1) := by
        exact (show min v (max u (start s n b (j.val+1))) = _ by
          rw [max_eq_right (hp.1.trans hl), min_eq_right hp.2])
      rw [ha,hb]
      linarith
    · rw [mul_zero]
      exact sub_nonneg.mpr (clip_mono u v hl)
  have he : ∑ j : Fin b, (f (j.val+1) - f j) = f b - f 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j), Finset.sum_range_sub]
  calc
    _ = (∑ j : Fin b, (len n b j : ℝ) * window s n b u v j) / n := by
      simp only [wt, div_mul_eq_mul_div, Finset.sum_div]
    _ ≤ (∑ j : Fin b, (f (j.val+1) - f j)) / (n : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => h j) (by positivity)
    _ ≤ _ := by
      rw [he]
      exact div_le_div_of_nonneg_right
        (sub_le_sub (min_le_left _ _) (le_min huv (le_max_left _ _))) (by positivity)

/-- One window starts at the child. The other reaches the right
end of the parent to account for the short path around a ring. -/
def penalty (s n b : ℕ) (r : ℝ) (i j : Fin b) :=
  window s n b (start s n b i) (start s n b i + 5*r) j +
    window s n b ((s:ℝ)+n - 3*r) ((s:ℝ)+n) j

theorem penalty_nn (s n b : ℕ) (r : ℝ) (i j : Fin b) :
    0 ≤ penalty s n b r i j :=
  add_nonneg (window_nn _ _ _ _ _ _) (window_nn _ _ _ _ _ _)

theorem row (s : ℕ) (hn : 0 < n) (hr : 0 ≤ r) (i : Fin b) :
    ∑ j : Fin b, wt n b j * penalty s n b r i j ≤ 8 * (r / n) := by
  simp only [penalty, mul_add, Finset.sum_add_distrib]
  refine (add_le_add (mass s hn b (le_add_of_nonneg_right (by positivity)))
    (mass s hn b (sub_le_self _ (by positivity)))).trans_eq ?_
  ring

theorem separate {i j : Fin b} (hij : i < j)
    (hi : (len n b i : ℝ) ≤ 2*r) (hj : (len n b j : ℝ) ≤ 2*r)
    (hp : penalty s n b r i j < 1) :
    start s n b (i.val+1) + r ≤ start s n b j ∧
    start s n b (j.val+1) + r ≤ (n : ℝ) + start s n b i := by
  have h₁ : start s n b i ≤ start s n b j := by
    unfold start
    exact_mod_cast (Nat.le_add_right _ _).trans (consecutive s n b hij)
  have h₂ : start s n b (j.val+1) ≤ (s:ℝ) + n := by
    rw [← finish]; unfold start
    exact_mod_cast inside s n b j
  have h₃ : (s:ℝ) ≤ start s n b i := by
    unfold start
    exact_mod_cast Nat.le_add_right _ _
  have hi' := finish s n b i
  have hj' := finish s n b j
  unfold penalty at hp
  constructor
  · by_contra! h
    have hx : window s n b (start s n b i) (start s n b i + 5*r) j = 1 :=
      ite_eq_left ⟨h₁, by linarith⟩
    rw [hx] at hp
    exact (not_lt_of_ge (le_add_of_nonneg_right (window_nn _ _ _ _ _ _))) hp
  · by_contra! h
    have hx : window s n b ((s:ℝ)+n-3*r) ((s:ℝ)+n) j = 1 :=
      ite_eq_left ⟨by linarith, h₂⟩
    rw [hx] at hp
    exact (not_lt_of_ge (le_add_of_nonneg_left (window_nn _ _ _ _ _ _))) hp

end
end FVNear
