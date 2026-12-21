module

public import TrueFourCycleRestoreSingleDiagonalShapes
public import TrueFourCycleRestoreMaskedWinner
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM
open scoped Classical
noncomputable section

theorem restore_single_diag_face_rim_slots {n : ℕ}
    (a b c d : Fin n) (h : distinctCycle a b c d) (T U : Offer)
    (hT : faceVerts T={a.val,b.val,c.val}) (hU : faceVerts U={a.val,c.val,d.val}) :
    (∀ i : Fin 4,nativeRimEdges a b c d i∈T.edges ↔ i.val<2) ∧
    (∀ i : Fin 4,nativeRimEdges a b c d i∈U.edges ↔ 2 ≤ i.val) := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := h
  have val_ne {a b : Fin n} (h : a≠b) : a.val≠b.val := fun z=>h (Fin.ext z)
  have ha := val_ne hab
  have hb := val_ne hac
  have hc := val_ne had
  have hd := val_ne hbc
  have he := val_ne hbd
  have hf := val_ne hcd
  constructor <;> intro i <;> fin_cases i <;>
    simp [nativeRimEdges,←mem_faceEdges,edge_mem_faceEdges_iff,hT,hU,
      ha,hb,hc,hd,he,hf,Ne.symm ha,Ne.symm hb,Ne.symm hc,Ne.symm hd,Ne.symm he,Ne.symm hf]

theorem restore_single_diag_left_three {n : ℕ}
    (a b c : Fin n) (T : Offer) (hT : faceVerts T={a.val,b.val,c.val})
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    faceEdges T={edge a.val b.val,edge b.val c.val,edge a.val c.val} := by
  have hn {a b : Fin n} (h : a≠b) : a.val≠b.val := fun z=>h (Fin.ext z)
  have hx := edge_mem_faceEdges_iff.mpr
    (show a.val∈faceVerts T ∧ b.val∈faceVerts T ∧ a.val≠b.val from by simp [hT,hn hab])
  have hy := edge_mem_faceEdges_iff.mpr
    (show b.val∈faceVerts T ∧ c.val∈faceVerts T ∧ b.val≠c.val from by simp [hT,hn hbc])
  have hz := edge_mem_faceEdges_iff.mpr
    (show a.val∈faceVerts T ∧ c.val∈faceVerts T ∧ a.val≠c.val from by simp [hT,hn hac])
  let E : Finset Edge := {edge a.val b.val,edge b.val c.val,edge a.val c.val}
  have hSub : E⊆faceEdges T := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have hxy : edge a.val b.val≠edge b.val c.val := by
    intro h
    rcases edge_eq_iff.mp h with h|h
    · exact hn hab h.1
    · exact hn hac h.1
  have hxz : edge a.val b.val≠edge a.val c.val := by
    intro h
    rcases edge_eq_iff.mp h with h|h
    · exact hn hbc h.2
    · exact hn hac h.1
  have hyz : edge b.val c.val≠edge a.val c.val := by
    intro h
    rcases edge_eq_iff.mp h with h|h
    · exact hn hab h.1.symm
    · exact hn hbc h.1
  have hC : (faceEdges T).card≤E.card := by
    rw [faceEdges_card]
    have h1 : edge a.val b.val∉({edge b.val c.val,edge a.val c.val}:Finset Edge) := by simp [hxy,hxz]
    have h2 : edge b.val c.val∉({edge a.val c.val}:Finset Edge) := by simp [hyz]
    unfold E
    rw [card_insert_of_not_mem h1,card_insert_of_not_mem h2,card_singleton]
  exact (eq_of_subset_of_card_le hSub hC).symm

theorem restore_single_diag_right_three {n : ℕ} (a c d : Fin n)
    (U : Offer) (hU : faceVerts U={a.val,c.val,d.val})
    (hac : a≠c) (had : a≠d) (hcd : c≠d) :
    faceEdges U={edge c.val d.val,edge d.val a.val,edge a.val c.val} := by
  rw [restore_single_diag_left_three a c d U hU hac had hcd]
  ext e
  rw [edge_comm d.val a.val]
  simp only [mem_insert,mem_singleton]
  tauto

end
end JSP960.TrueFourCycle
