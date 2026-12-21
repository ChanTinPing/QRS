module

public import BookPrivateCavitySameMStaticForestAttachment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

def outwardAttachmentRoster (N : V→Finset V) (S : Finset V) (k : ℕ) : Finset (List V) :=
  (S.biUnion (fixedStartHostWalk N k)).filter (fun p=>p.Nodup ∧ ∀ x∈p.tail,x∉S)

theorem outwardAttachment_count (N : V→Finset V) (S : Finset V) (d k : ℕ)
    (hN : ∀ x,(N x).card≤d) :
    (outwardAttachmentRoster N S k).card≤S.card*d^k := by
  unfold outwardAttachmentRoster
  calc
    _ ≤ (S.biUnion (fixedStartHostWalk N k)).card := Finset.card_filter_le _ _
    _ ≤ ∑ x∈S,(fixedStartHostWalk N k x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x∈S,d^k := Finset.sum_le_sum fun x _=>fixedStartHostWalk_count N d hN k x
    _ = _ := by simp [nsmul_eq_mul]

theorem outwardAttachment_card_fresh (N : V→Finset V) (S : Finset V) (k : ℕ)
    (p : List V) (hp : p∈outwardAttachmentRoster N S k) :
    (p.tail.toFinset).card=k ∧ Disjoint p.tail.toFinset S := by
  obtain ⟨hWalk,hN,hFresh⟩ := Finset.mem_filter.mp hp
  obtain ⟨x,_,hW⟩ := Finset.mem_biUnion.mp hWalk
  refine ⟨?_,Finset.disjoint_left.mpr (fun x hx hS=>hFresh x (List.mem_toFinset.mp hx) hS)⟩
  have hn : p.tail.Nodup := by
    cases p with
    | nil => simp
    | cons x l => exact (List.nodup_cons.mp hN).2
  rw [List.toFinset_card_of_nodup hn]
  have he := fixedStartHostWalk_length N k x hW
  cases p <;> simp_all

theorem outwardAttachment_growth (N : V→Finset V) (S : Finset V) (k : ℕ)
    (p : List V) (hp : p∈outwardAttachmentRoster N S k) :
    (S∪p.tail.toFinset).card=S.card+k := by
  obtain ⟨hc,hd⟩ := outwardAttachment_card_fresh N S k p hp
  rw [Finset.card_union_of_disjoint hd.symm,hc]

end JSP960.BookPrivateCavity.SameM
