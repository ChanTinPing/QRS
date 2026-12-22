module

-- Source-only: union over actual positions after collapsing the last-endpoint fibres.
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section
variable {I W : Type*} [Fintype W]

set_option maxHeartbeats 300000 in
/-- Charge only the paid set of position pairs, after the final
endpoint index has already collapsed. The ambient W may be all words
with one fixed start; no extra endpoint count enters the union. -/
theorem adjacent_free_word_pair_union {L : ℕ} (label : W→Fin (L+1)→I)
    (weight : W→ℝ) (hW : ∀ w,0≤weight w)
    (isChord : I→I→Prop) {R C : ℝ}
    (hR : ∀ i j : Fin (L+1),(∑ w,if i<j ∧ label w i=label w j then weight w else 0)≤R)
    (hC : ∀ i j : Fin (L+1),(∑ w,if Function.Injective (label w) ∧
      i.val+1<j.val ∧ ¬(i.val=0 ∧ j.val=L) ∧ isChord (label w i) (label w j) then weight w else 0)≤C) :
    (∑ w,if ¬Function.Injective (label w) then weight w else 0) +
    (∑ w, if Function.Injective (label w) ∧ (∃ i j : Fin (L+1),
      i.val+1<j.val ∧ ¬(i.val=0 ∧ j.val=L) ∧ isChord (label w i) (label w j)) then weight w else 0)≤
      ((L+1:ℕ):ℝ)^2*(R+C) := by
  classical
  let P (i j : Fin (L+1)) (w : W) := i<j ∧ label w i=label w j
  let Q (i j : Fin (L+1)) (w : W) := Function.Injective (label w) ∧
    i.val+1<j.val ∧ ¬(i.val=0 ∧ j.val=L) ∧ isChord (label w i) (label w j)
  have hUnion (p : W→Prop) [DecidablePred p]
      (E : Fin (L+1)→Fin (L+1)→W→Prop) [∀ i j,DecidablePred (E i j)]
      (hEvent : ∀ w,p w → ∃ i j,E i j w) :
      (∑ w,if p w then weight w else 0)≤
      ∑ i,∑ j,∑ w,if E i j w then weight w else 0 := by
    have hPoint (w : W) :
        (if p w then weight w else 0)≤∑ i,∑ j,if E i j w then weight w else 0 := by
      by_cases hw : p w
      · rw [ite_eq_left hw]
        obtain ⟨i,j,h⟩ := hEvent w hw
        calc
          _ = (if E i j w then weight w else 0) := (ite_eq_left h).symm
          _ ≤ ∑ z,if E i z w then weight w else 0 :=
            Finset.single_le_sum (f:=fun z=>if E i z w then weight w else 0) (fun z _=>(by split <;> first | exact hW w | exact le_rfl)) (mem_univ j)
          _ ≤ _ := Finset.single_le_sum
            (f:=fun j=>∑ z,if E j z w then weight w else 0)
            (fun j _=>Finset.sum_nonneg (fun z _=>(by split <;> first | exact hW w | exact le_rfl))) (mem_univ i)
      · rw [ite_eq_right hw]
        exact Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>(by split <;> first | exact hW w | exact le_rfl)))
    calc
      _≤∑ w,∑ i,∑ j,if E i j w then weight w else 0 := Finset.sum_le_sum (fun w _=>hPoint w)
      _=_ := by
        rw [Finset.sum_comm (s:=(univ : Finset W)) (t:=(univ : Finset (Fin (L+1))))]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
  have hP (w : W) : (¬Function.Injective (label w))↔∃ i j,P i j w := by
    constructor
    · intro hw
      apply Classical.byContradiction
      intro hNo
      apply hw
      intro i j he
      rcases lt_trichotomy i j with h|h|h
      · exact (hNo ⟨i,j,h,he⟩).elim
      · exact h
      · exact (hNo ⟨j,i,h,he.symm⟩).elim
    · rintro ⟨i,j,hi,he⟩ hI
      exact hi.ne (hI he)
  have hQ (w : W) : (Function.Injective (label w) ∧ (∃ i j : Fin (L+1),
      i.val+1<j.val ∧ ¬(i.val=0 ∧ j.val=L) ∧ isChord (label w i) (label w j)))↔∃ i j,Q i j w := by
    constructor
    · rintro ⟨hi,i,j,hm⟩
      exact ⟨i,j,hi,hm⟩
    · rintro ⟨i,j,hi,hm⟩
      exact ⟨hi,i,j,hm⟩
  calc
    _≤(∑ i,∑ j,∑ w,if i<j ∧ label w i=label w j then weight w else 0)+(∑ i,∑ j,∑ w,if Function.Injective (label w) ∧
          i.val+1<j.val ∧ ¬(i.val=0 ∧ j.val=L) ∧ isChord (label w i) (label w j) then weight w else 0) :=
      add_le_add (hUnion (fun w => ¬ Function.Injective (label w))
        (fun i j w => i<j ∧ label w i=label w j) (fun w => (hP w).mp))
        (hUnion (fun w => Function.Injective (label w) ∧ (∃ i j : Fin (L+1),
          i.val+1<j.val ∧ ¬(i.val=0 ∧ j.val=L) ∧ isChord (label w i) (label w j)))
          (fun i j w => Function.Injective (label w) ∧
            i.val+1<j.val ∧ ¬(i.val=0 ∧ j.val=L) ∧ isChord (label w i) (label w j))
          (fun w => (hQ w).mp))
    _≤(∑ _ : Fin (L+1),∑ _ : Fin (L+1),R)+(∑ _ : Fin (L+1),∑ _ : Fin (L+1),C) :=
      add_le_add (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hR i j)))
        (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hC i j)))
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

#print axioms adjacent_free_word_pair_union
end
end JSP960.TrueFourCycle
