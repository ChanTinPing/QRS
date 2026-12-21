module

public import RemovalTerminalLawEarlyTrackingBFLMarkedSuccessor
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

def bflOldPred (w : List LadderLetter) (v : ℕ) : ℕ :=
  (olderLadderPred? w v).getD 0

theorem bfl_oneescape_pred_some (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (hc : escapeCount w=1)
    (e v : ℕ) (he : 2≤e) (hee : w[e-2]?=some .escape)
    (hv : 2≤v) (hvt : v≤t.last) (hn : v≠e) :
    olderLadderPred? w v=some (bflOldPred w v) := by
  cases hp : olderLadderPred? w v with
  | none =>
    have he' := (bfl_marked_incoming M hM w t ht hB v hv hvt).2.1.mp hp
    have H := oneescape_unique_index w hc _ _ he' hee
    omega
  | some x => simp [bflOldPred,hp]

theorem bfl_oneescape_gain (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (hc : escapeCount w=1)
    (e : ℕ) (he : 2≤e) (hee : w[e-2]?=some .escape)
    (C F : Finset ℕ) (V : Finset Edge)
    (hD : Disjoint C F) (hF : ∀ v∈F,2≤v ∧ v<t.last)
    (hprior : ∀ v∈F,∀ x<v,x∈C∪F)
    (hV : ∀ ed∈V,ed∈t.edges ∧ ed.1∈F ∧ ed.2∈C) :
    (selectedInside C t.edges).card+2*F.card+V.card ≤
      (selectedInside (C∪F) t.edges).card+(if e∈F then 1 else 0) := by
  let par := bflOldPred w
  have P (v : ℕ) (hv : v∈F.erase e) :
      olderLadderPred? w v=some (par v) ∧ par v+2≤v ∧ (par v,v)∈t.edges := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
    have hp := bfl_oneescape_pred_some M hM w t ht hB hc e v he hee
      (hF v hm).1 (hF v hm).2.le hne
    have G := bfl_marked_incoming M hM w t ht hB v (hF v hm).1 (hF v hm).2.le
    exact ⟨hp,(G.2.2 _ hp).1,G.1 _ |>.mpr (Or.inr hp)⟩
  have H := bfl_marked_gap_incoming_gain t.edges C F e par V hD
    (by intro v hv; have HH := (P v hv).2.1; omega)
    (by intro v hv
        have G := bfl_marked_incoming M hM w t ht hB v (hF v hv).1 (hF v hv).2.le
        exact ⟨G.1 _ |>.mpr (Or.inl rfl),hprior v hv _ (by have := hF v hv; omega)⟩)
    (by intro v hv
        have H := P v hv
        exact ⟨H.2.2,hprior v (Finset.mem_of_mem_erase hv) _ (by omega)⟩) hV
  by_cases hh : e∈F
  · have hf := Finset.card_erase_add_one hh
    rw [ite_eq_left hh]
    omega
  · rw [Finset.erase_eq_of_notMem hh] at H
    rw [ite_eq_right hh]
    omega

end JSP960.RemovalTerminalLaw
