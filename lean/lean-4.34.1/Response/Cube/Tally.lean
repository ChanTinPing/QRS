module

public import Response.Cube.ActualBudget
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Route
open Spine

variable {d n m k : ℕ} {t : ℝ} {X : Space}

/-- The sibling branch has no successful earlier blocking factor.
Here each of the three children of a single blocker must be accepted. -/
def clear (T : Tree) (x : (row T m).Ω) (u : ℝ) :=
  ∀ l, ¬ ∀ j, x l j ∈ T.atTime u

theorem clear_pass (T : Tree) (x : (row T m).Ω) (u : ℝ) :
    clear T x u ↔ x ∈ pass T.X m (T.atTime u) := by
  simp [clear,pass,atAll,mem_pi]

theorem earlier (q : Route d n (d-2) k) (hm : d-2 ≤ m+1)
    (j : Fin (m+1)) (i a : Fin 3) (x : (row (subtree d (n+1)) (m+1)).Ω)
    (bound : (x j a).1 ≤ t) (maximum : ∀ b, (x j b).1 ≤ (x j a).1)
    (inside : (x j i).2 ∈ q.p.visits (x j a).1)
    (before : q.p.time (x j i).2 < (x j i).1)
    (other : ∀ l ≠ j, ¬∀ b, x l b ∈ (subtree d (n+1)).atTime (x j a).1)
    (merged : ∀ b ≠ i, clear (subtree d n) (x j b).2
      (min (q.p.time (x j i).2) (x j b).1)) :
    x ∈ (q.next hm j i a).p.visits t := by
  apply Traced.reaches q.p hm j i (flipOf i a) (sibOf i a) x t (x j a).1 _ bound
    maximum inside before
  · exact (clear_pass _ _ _).mp (fun l => other _ (Fin.succAbove_ne j l))
  · exact fun b h => (clear_pass _ _ _).mp (merged _ h)
  · have h := congrArg (fun b => (x j b).1) (chosen i a)
    split at h <;> simp_all only [Bool.not_eq_true,ite_eq_left,ite_eq_right]

theorem bit_of {α : Type} {E : Set α} {x : α} (hx : x ∈ E) : bit E x = 1 :=
  indicator_of_mem hx _

theorem label_cost {F : Charges X d t} {x : X.Ω} {i : Code d k}
    (v : x ∈ F.visit k i) (S : Finset (Fin d))
    (raw : ∀ b ∈ S, x ∈ F.mark k i 0 b) :
    1+3*(S.card:ℝ) ≤ chargeAt F k i x := by
  have h : (S.card:ℝ) ≤ ∑ b, bit (F.mark k i 0 b) x := by
    calc
      _ = ∑ _ ∈ S, (1:ℝ) := by simp
      _ = ∑ b ∈ S, bit (F.mark k i 0 b) x := Finset.sum_congr rfl
        (fun b hb => (bit_of (raw b hb)).symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => bit_nn _ _)
  have h' := h.trans (Finset.single_le_sum (f:=fun a : Fin 3 =>
    ∑ b, bit (F.mark k i a b) x) (fun _ _ => Finset.sum_nonneg fun _ _ => bit_nn _ _)
    (Finset.mem_univ 0))
  rw [chargeAt,bit_of v]
  linarith

theorem tally (hd : 4 ≤ d) (lo : 0 ≤ t) (hi : t ≤ 1)
    {π : X.Ω → (rows d n).Ω} (hπ : Draw X (rows d n) π)
    (x : X.Ω) (seen : ∀ k, Finset (Code d k))
    (raw : ∀ k, Code d k → Finset (Fin d))
    (visits : ∀ k (h : k ≤ n), ∀ i ∈ seen k,
      π x ∈ (build hd (show d-2 ≤ d-1 by omega) h i).p.visits t)
    (marks : ∀ k (h : k ≤ n), ∀ i ∈ seen k, ∀ b ∈ raw k i,
      let q := build hd (show d-2 ≤ d-1 by omega) h i
      q.test b (π x) ∈ triple d q.depth t) :
    1 + ∑ k ∈ Finset.range (n+1), ∑ i ∈ seen k, (1+3*((raw k i).card:ℝ))
      ≤ counter hd lo hi hπ x := by
  unfold counter load
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro k hk
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (seen k)) _)
  · apply Finset.sum_le_sum
    intro i he
    refine label_cost ?_ (raw k i) ?_
    · simp only [charges,dite_eq_left h,mem_preimage]
      exact visits k h i he
    · intro b hb
      simp only [charges,dite_eq_left h,mem_preimage]
      exact ⟨visits k h i he,marks k h i he b hb⟩
  · intro i _ _
    exact mul_nonneg (by norm_num) (add_nonneg (bit_nn _ _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bit_nn _ _))

end Response.Cube.Ideal.Route
