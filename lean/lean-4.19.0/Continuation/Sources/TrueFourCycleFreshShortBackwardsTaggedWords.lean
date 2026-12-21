module

public import TrueFourCycleFreshShortBackwardsTimePayment
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators Classical
noncomputable section

variable {X Y : Type*} [DecidableEq Y]

/-- An actual word at a chosen invalid position is fully encoded by
its literal sequence of face/child resources; the remaining choices
use only the positive enlarged roster. -/
def offFreshBackwardTaggedWords (next bad : X→Finset Y) (advance : X→Y→X) :
    ℕ→ℕ→X→Finset (List Y)
  | 0,_,_=>{[]}
  | n+1,0,x=>(bad x).biUnion (fun y=>
      (offFreshBackwardTaggedWords next bad advance n n (advance x y)).image (List.cons y))
  | n+1,j+1,x=>(next x).biUnion (fun y=>
      (offFreshBackwardTaggedWords next bad advance n j (advance x y)).image (List.cons y))

theorem off_fresh_backward_words_card_le
    (next bad : X→Finset Y) (advance : X→Y→X) :
    ∀ n j x,(offFreshBackwardTaggedWords next bad advance n j x).card≤
      offFreshBackwardTaggedCount next bad advance n j x := by
  intro n
  induction n with
  | zero => intro j x; simp [offFreshBackwardTaggedWords,offFreshBackwardTaggedCount]
  | succ n ih =>
    intro j x
    cases j with
    | zero =>
      simp only [offFreshBackwardTaggedWords,offFreshBackwardTaggedCount]
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun y _=>?_ )
      exact Finset.card_image_le.trans (ih n _)
    | succ j =>
      simp only [offFreshBackwardTaggedWords,offFreshBackwardTaggedCount]
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun y _=>?_ )
      exact Finset.card_image_le.trans (ih j _)

def offFreshBackwardWordAccept (next bad : X→Finset Y) (advance : X→Y→X) :
    (L : List Y)→ℕ→X→Prop
  | [],_,_=>True
  | y::L,0,x=>y∈bad x ∧ offFreshBackwardWordAccept next bad advance L L.length (advance x y)
  | y::L,j+1,x=>y∈next x ∧ offFreshBackwardWordAccept next bad advance L j (advance x y)

theorem off_fresh_backward_actual_word_mem (next bad : X→Finset Y)
    (advance : X→Y→X) (L : List Y) :
    ∀ j x,offFreshBackwardWordAccept next bad advance L j x →
      L∈offFreshBackwardTaggedWords next bad advance L.length j x := by
  induction L with
  | nil => intro j x _; simp [offFreshBackwardTaggedWords]
  | cons y L ih =>
    intro j x h
    cases j with
    | zero =>
      obtain ⟨hy,hL⟩ := h
      apply Finset.mem_biUnion.mpr
      exact ⟨y,hy,Finset.mem_image.mpr ⟨L,ih L.length _ hL,rfl⟩⟩
    | succ j =>
      obtain ⟨hy,hL⟩ := h
      apply Finset.mem_biUnion.mpr
      exact ⟨y,hy,Finset.mem_image.mpr ⟨L,ih j _ hL,rfl⟩⟩

/-- A concrete original word plus its first bad coordinate maps into
the union. Its bound pays at most one marked choice per word. -/
theorem off_fresh_backward_actual_invalid_roster_card
    (next bad : X→Finset Y) (advance : X→Y→X) (n : ℕ) (x : X)
    (A : Finset (List Y))
    (hA : ∀ w∈A,w.length=n ∧ ∃ j<n,offFreshBackwardWordAccept next bad advance w j x) :
    A.card≤∑ j∈Finset.range n,offFreshBackwardTaggedCount next bad advance n j x := by
  let B := (Finset.range n).biUnion (fun j=>offFreshBackwardTaggedWords next bad advance n j x)
  have hAB : A⊆B := by
    intro w hw
    obtain ⟨hL,j,hJ,hW⟩ := hA w hw
    have hh := off_fresh_backward_actual_word_mem next bad advance w j x hW
    rw [hL] at hh
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hJ,hh⟩
  exact (Finset.card_le_card hAB).trans
    (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun j _=>off_fresh_backward_words_card_le next bad advance n j x))

end
end JSP960.TrueFourCycle
