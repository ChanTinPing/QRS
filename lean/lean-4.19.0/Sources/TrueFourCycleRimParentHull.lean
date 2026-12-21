module

public import Mathlib.Data.Finset.Basic
@[expose] public section

/-! Geometry of an indexed rim cut at its one non-ordinary edge.
Each interior indexed site has at most one earlier rim neighbor, since
its other physical parent is the anchor. This lemma needs no project
definitions or probabilistic hypothesis. -/
namespace JSP960.TrueFourCycle

private theorem rim_left_ascending (r : ℕ → ℕ) (a : ℕ)
    (hStart : r 0 = 0) (hPositive : ∀ i, i < a → 0 < r (i + 1))
    (hDistinct : ∀ i, i < a → r i ≠ r (i + 1))
    (hNoPeak : ∀ i, i + 1 < a → r i < r (i + 1) → ¬ r (i + 2) < r (i + 1)) :
    ∀ i, i < a → r i < r (i + 1) := by
  intro i
  induction i with
  | zero =>
      intro hi
      rw [hStart]
      exact hPositive 0 hi
  | succ i ih =>
      intro hi
      exact lt_of_le_of_ne (Nat.le_of_not_gt (hNoPeak i hi (ih (by omega)))) (hDistinct (i+1) hi)

private theorem rim_right_descending (r : ℕ → ℕ) (a b : ℕ)
    (hEnd : r b = 0) (hPositive : ∀ i, a < i → i < b → 0 < r i)
    (hDistinct : ∀ i, a < i → i < b → r i ≠ r (i + 1))
    (hNoPeak : ∀ i, a < i → i + 1 < b →
      r (i + 2) < r (i + 1) → ¬ r i < r (i + 1)) :
    ∀ d, a < b - (d + 1) → d < b → r (b-d) < r (b - (d+1)) := by
  intro d
  induction d with
  | zero =>
      intro ha hb
      simpa [hEnd] using hPositive (b-1) (by simpa using ha) (by omega)
  | succ d ih =>
      intro ha hb
      let i := b - (d + 2)
      have hi : i+2 = b-d := by dsimp [i]; omega
      have hi1 : i+1 = b-(d+1) := by dsimp [i]; omega
      have hh := ih (by omega) (by omega)
      have hl : r (i+1) ≤ r i := by
        apply Nat.le_of_not_gt
        exact hNoPeak i (by simpa [i] using ha) (by omega) (by rwa [hi,hi1])
      exact hi1 ▸ (lt_of_le_of_ne hl ((hDistinct i (by simpa [i] using ha) (by omega)).symm))

def RimParentClosed {V : Type*} (P : V → V → Prop) (U : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ U → P x y → y ∈ U

def RimParentHull {V : Type*} (P : V → V → Prop) (I S : Set V) : Prop :=
  I ⊆ S ∧ RimParentClosed P S ∧
    ∀ U, I ⊆ U → RimParentClosed P U → S ⊆ U

theorem rimParentHull_unique {V : Type*} {P : V → V → Prop} {I S U : Set V}
    (hS : RimParentHull P I S) (hU : RimParentHull P I U) : S = U :=
  Set.Subset.antisymm (hS.2.2 U hU.1 hU.2.1) (hU.2.2 S hS.1 hS.2.1)

theorem indexed_rim_cut_parent_hull
    {V : Type*} (P : V → V → Prop) (x : ℕ → V) (rank : ℕ → ℕ)
    (b j : ℕ) (v : V) (S I : Set V) (hjb : j < b)
    (hS : S = {y | y = v ∨ ∃ i ≤ b, y = x i})
    (hIS : I ⊆ S) (hClosed : RimParentClosed P S)
    (hSeeds : v ∈ I ∧ x j ∈ I ∧ x (j+1) ∈ I)
    (hStart : rank 0 = 0) (hEnd : rank b = 0)
    (hPos : ∀ i, 0 < i → i < b → 0 < rank i)
    (hDistinct : ∀ i < b, i ≠ j → rank i ≠ rank (i+1))
    (hNoPeak : ∀ i, i+1 < b → i ≠ j → i+1 ≠ j →
      rank i < rank (i+1) → ¬ rank (i+2) < rank (i+1))
    (hForward : ∀ i < b, i ≠ j → rank i < rank (i+1) → P (x (i+1)) (x i))
    (hBackward : ∀ i < b, i ≠ j → rank (i+1) < rank i → P (x i) (x (i+1))) :
    RimParentHull P I S := by
  have hL : ∀ i < j, rank i < rank (i+1) :=
    rim_left_ascending rank j hStart (fun i hi => hPos (i+1) (by omega) (by omega))
      (fun i hi => hDistinct i (by omega) (by omega))
      (fun i hi => hNoPeak i (by omega) (by omega) (by omega))
  have hR : ∀ i, j < i → i < b → rank (i+1) < rank i := by
    intro i hi hj
    let d := b-(i+1)
    have e0 : b-d=i+1 := by dsimp [d]; omega
    have e1 : b-(d+1)=i := by dsimp [d]; omega
    have h := rim_right_descending rank j b hEnd (fun i h => hPos i (by omega))
      (fun i h k => hDistinct i k (by omega))
      (fun i h k l => hNoPeak i k (by omega) (by omega) |>.mt (not_not_intro l))
      d (by simpa [e1] using hi) (by dsimp [d]; omega)
    simpa only [e0,e1] using h
  refine ⟨hIS,hClosed,?_⟩
  intro U hIU hU
  have hr : ∀ i, j+1 ≤ i → i ≤ b → x i ∈ U := by
    intro i hi hj
    induction i, hi using Nat.le_induction with
    | base => exact hIU hSeeds.2.2
    | succ i hi ih =>
        have hp : P (x i) (x (i+1)) :=
          hBackward i (by omega) (by omega) (hR i (by omega) (by omega))
        exact hU (ih (by omega)) hp
  have hl : ∀ d ≤ j, x (j-d) ∈ U := by
    intro d
    induction d with
    | zero => intro _; simpa using hIU hSeeds.2.1
    | succ d ih =>
        intro hd
        let i := j-(d+1)
        have he : i+1 = j-d := by dsimp [i]; omega
        have hp : P (x (i+1)) (x i) :=
          hForward i (by dsimp [i]; omega) (by dsimp [i]; omega)
            (hL i (by dsimp [i]; omega))
        have hu : x (i+1) ∈ U := by rw [he]; exact ih (by omega)
        exact hU hu hp
  rw [hS]
  rintro y (rfl|⟨i,hi,rfl⟩)
  · exact hIU hSeeds.1
  · by_cases hj : i≤j
    · have he : j-(j-i)=i := by omega
      simpa only [he] using hl (j-i) (by omega)
    · exact hr i (by omega) hi

end JSP960.TrueFourCycle
