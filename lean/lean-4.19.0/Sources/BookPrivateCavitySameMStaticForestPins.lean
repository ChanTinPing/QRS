module

public import BookPrivateCavitySameMStaticForestCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

def forestTouched : Finset V→List (List V)→Finset V
  | S,[]=>S
  | S,p::ps=>forestTouched (S∪p.tail.toFinset) ps

theorem forestTouched_card (N : V→Finset V) (ks : List ℕ) (S : Finset V) (ps : List (List V))
    (h : ps∈forestAttachmentRoster N ks S) :
    (forestTouched S ps).card=S.card+ks.sum := by
  induction ks generalizing S ps with
  | nil =>
    have hs : ps=[] := Finset.mem_singleton.mp h
    simp [hs,forestTouched]
  | cons k ks ih =>
    obtain ⟨p,hP,hIm⟩ := Finset.mem_biUnion.mp h
    obtain ⟨q,hQ,rfl⟩ := Finset.mem_image.mp hIm
    rw [forestTouched,ih (S∪p.tail.toFinset) q hQ,outwardAttachment_growth N S k p hP]
    simp [Nat.add_assoc]

def forestPins (S : Finset V) (ps : List (List V)) (col : V→Bool) : RowState V :=
  ((forestTouched S ps).filter (fun x=>col x=true),
    (forestTouched S ps).filter (fun x=>col x=false))

theorem forestPins_card (N : V→Finset V) (ks : List ℕ) (S : Finset V) (ps : List (List V))
    (h : ps∈forestAttachmentRoster N ks S) (col : V→Bool) :
    (forestPins S ps col).1.card+(forestPins S ps col).2.card=S.card+ks.sum := by
  let T := forestTouched S ps
  let A := T.filter (fun x=>col x=true)
  let B := T.filter (fun x=>col x=false)
  have hu : A∪B=T := by
    ext x
    cases h : col x <;> simp [A,B,h]
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    rw [h1] at h2
    contradiction
  change A.card+B.card=S.card+ks.sum
  rw [←Finset.card_union_of_disjoint hd,hu]
  exact forestTouched_card N ks S ps h

end JSP960.BookPrivateCavity.SameM
