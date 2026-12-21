module

public import BookPrivateCavityBridge
public import BookJointSurvivalPairedCut
@[expose] public section

namespace JSP960.BookPrivateCavity

variable {E T : Type*} [DecidableEq E] [DecidableEq T]

/-- Child endpoints on a finite triangular incidence system. -/
structure FaceCut (face : Finset E) (e : E) where
  left : E
  right : E
  distinct : left ≠ right
  exactPair : face.erase e = {left, right}

theorem faceCut_nonempty {face : Finset E} {e : E} (hface : face.card = 3) (h : e ∈ face) :
    Nonempty (FaceCut face e) := by
  have h' : (face.erase e).card = 2 := by rw [Finset.card_erase_of_mem h, hface]
  obtain ⟨l,r,hne,heq⟩ := Finset.card_eq_two.mp h'
  exact ⟨⟨l,r,hne,heq⟩⟩

noncomputable def faceCut (face : Finset E) (e : E) (hface : face.card = 3) (h : e ∈ face) :
    FaceCut face e := Classical.choice (faceCut_nonempty hface h)

noncomputable def cutCatalog (offs : Finset T) (face : T → Finset E)
    (hface : ∀ a, (face a).card = 3) : Catalog (E := E) (T := T) where
  offers e := offs.filter (fun a => e ∈ face a)
  left e a := if h : e ∈ face a then (faceCut (face a) e (hface a) h).left else e
  right e a := if h : e ∈ face a then (faceCut (face a) e (hface a) h).right else e

omit [DecidableEq T] in
theorem cutCatalog_children (offs : Finset T) (face : T → Finset E)
    (hface : ∀ a, (face a).card = 3)
    (e : E) (a : T) (h : e ∈ face a) :
    let C := cutCatalog offs face hface
    (face a).erase e = {C.left e a, C.right e a} ∧ C.left e a ≠ C.right e a := by
  dsimp [cutCatalog]
  simp only [dite_eq_left h]
  exact ⟨(faceCut _ _ _ h).exactPair,(faceCut _ _ _ h).distinct⟩

omit [DecidableEq T] in
theorem cutCatalog_incidence (offs : Finset T) (face : T → Finset E)
    (hface : ∀ a, (face a).card = 3)
    (e : E) (a : T) (ha : a ∈ (cutCatalog offs face hface).offers e) :
    let C := cutCatalog offs face hface
    a ∈ C.offers (C.left e a) ∧ a ∈ C.offers (C.right e a) := by
  let C := cutCatalog offs face hface
  have hh : a ∈ offs ∧ e ∈ face a := Finset.mem_filter.mp ha
  have heq := (cutCatalog_children offs face hface e a hh.2).1
  change (face a).erase e = {C.left e a, C.right e a} at heq
  have hl : C.left e a ∈ (face a).erase e := by rw [heq]; simp
  have hr : C.right e a ∈ (face a).erase e := by rw [heq]; simp
  exact ⟨Finset.mem_filter.mpr ⟨hh.1, Finset.mem_of_mem_erase hl⟩,
    Finset.mem_filter.mpr ⟨hh.1, Finset.mem_of_mem_erase hr⟩⟩

theorem cutCatalog_child_nonempty (offs : Finset T) (face : T → Finset E)
    (hface : ∀ a, (face a).card = 3)
    (hmin : ∀ e, 2 ≤ ((cutCatalog offs face hface).offers e).card)
    (e : E) (a : T) (ha : a ∈ (cutCatalog offs face hface).offers e) :
    let C := cutCatalog offs face hface
    ((C.offers (C.left e a)).erase a).Nonempty := by
  let C := cutCatalog offs face hface
  change ((C.offers (C.left e a)).erase a).Nonempty
  have ha' := (cutCatalog_incidence offs face hface e a ha).1
  rw [← Finset.card_pos, Finset.card_erase_of_mem ha']
  have h : 2 ≤ (C.offers (C.left e a)).card := hmin (C.left e a)
  exact Nat.sub_pos_of_lt h

section Physical

open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival

noncomputable local instance : DecidableEq Offer := Classical.decEq _

abbrev CutEdge (g : Graph) := {e : Edge // e ∈ g.toFinset}
abbrev CutFace (os : Finset Offer) := {a : Offer // a ∈ os}

def physicalFace (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (a : CutFace os) : Finset (CutEdge g) :=
  (faceEdges a.1).attach.map
    ⟨fun (e : {x // x ∈ faceEdges a.1}) => (⟨e.1, List.mem_toFinset.mpr
      (eligible_iff_edges.mp (hw a.1 a.2) e.1 (mem_faceEdges.mp e.2))⟩ : CutEdge g),
      fun _ _ h => Subtype.ext (congrArg (fun y : CutEdge g => y.1) h)⟩

theorem physicalFace_card (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (a : CutFace os) :
    (physicalFace g os hw a).card = 3 := by
  rw [physicalFace, Finset.card_map, Finset.card_attach, faceEdges_card]

theorem mem_physicalFace (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (a : CutFace os) (e : CutEdge g) :
    e ∈ physicalFace g os hw a ↔ e.1 ∈ faceEdges a.1 := by
  unfold physicalFace
  constructor
  · intro h
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp h
    have hh := congrArg (fun y : CutEdge g => y.1) hx
    change x.1 = e.1 at hh
    rw [← hh]
    exact x.2
  · intro he
    exact Finset.mem_map.mpr ⟨⟨e.1,he⟩,Finset.mem_attach _ _,by exact Subtype.ext (show e.1 = e.1 from rfl)⟩

noncomputable def physicalCatalog (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) : Catalog (E := CutEdge g) (T := CutFace os) :=
  cutCatalog os.attach (physicalFace g os hw) (physicalFace_card g os hw)

theorem mem_physicalCatalog (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (a : CutFace os) (e : CutEdge g) :
    a ∈ (physicalCatalog g os hw).offers e ↔ e.1 ∈ faceEdges a.1 := by
  change a ∈ os.attach.filter (fun a => e ∈ physicalFace g os hw a) ↔ _
  rw [Finset.mem_filter, mem_physicalFace]
  simp

theorem physical_paired_cut_disjoint (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (p : CutFace os) (e f : CutEdge g) (hne : e ≠ f)
    (he : e.1 ∈ faceEdges p.1) (hf : f.1 ∈ faceEdges p.1) :
    let C := physicalCatalog g os hw
    Disjoint ((C.offers e).erase p) ((C.offers f).erase p) := by
  dsimp only
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hne' : e.1 ≠ f.1 := fun h => hne (Subtype.ext h)
  have h := offer_eq_of_two_edges hne' he hf
    ((mem_physicalCatalog g os hw u e).mp (Finset.mem_of_mem_erase hu))
    ((mem_physicalCatalog g os hw u f).mp (Finset.mem_of_mem_erase hv))
  exact (Finset.mem_erase.mp hu).1 (Subtype.ext h.symm)

end Physical

end JSP960.BookPrivateCavity
