module

public import BookJointSurvivalOutsideForest
public import BookJointSurvivalRepeatGeometry
@[expose] public section

/-! Cut ordinary branches cannot share a focus: child calls propagate
only into the parent-chain basin of one current resource. -/

namespace JSP960.BookJointSurvival
open Set JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival

theorem ResourceForest.basin_child {A : Type*} (T : ResourceForest A)
    (core : Finset A) {root x p : A}
    (h : T.upOutside core x p) (hp : p ∈ T.outsideBasin core root) :
    x ∈ T.outsideBasin core root :=
  ⟨h.1,h.2.2.1,hp.2.2.head h⟩

def ResourceForest.callFootprint {A : Type*} (T : ResourceForest A)
    (core entries : Finset A) : Set A :=
  {x | ∃ a ∈ entries, x ∈ T.outsideBasin core a}

/-- Calls can focus on two resources; every ordinary child still
follows one actual backwards parent edge into one of the entry basins. -/
theorem ResourceForest.focuses_stay_in_footprint {A C : Type*} (T : ResourceForest A)
    (core entries : Finset A) (calls : C → C → Prop) (focus : C → Finset A)
    (hChild : ∀ c d, calls c d → ∀ x ∈ focus d, ∃ p ∈ focus c, T.upOutside core x p)
    {c d : C} (hStart : ↑(focus c) ⊆ T.callFootprint core entries)
    (hPath : Relation.ReflTransGen calls c d) :
    ↑(focus d) ⊆ T.callFootprint core entries := by
  induction hPath with
  | refl => exact hStart
  | tail _ h ih =>
    intro x hx
    obtain ⟨p,hp,hUp⟩ := hChild _ _ h x hx
    obtain ⟨root,hroot,hPath⟩ := ih hp
    exact ⟨root,hroot,T.basin_child core hUp hPath⟩

theorem ResourceForest.disjoint_call_footprints {A : Type*} (T : ResourceForest A)
    (core s t : Finset A)
    (hS : ∀ a ∈ s, T.outsideRoot core a) (hT : ∀ a ∈ t, T.outsideRoot core a)
    (hDis : Disjoint s t) :
    Disjoint (T.callFootprint core s) (T.callFootprint core t) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨b,hb,hy⟩ := hy
  have hab := T.outside_root_unique_path core (hS a ha) (hT b hb) hx.2.2 hy.2.2
  exact Finset.disjoint_left.mp hDis ha (hab.symm ▸ hb)

/-- At the resource level there are two distinct no-repeat mechanisms.
Different assay entry groups cannot share a single focus at all.
Different resources could list the same eager type only via the unique
ordinary parent or a registered exceptional face. This lemma isolates
exactly the same-assay slot injection and the exceptional-face cut as
the remaining data to check for a compiled trace. -/
theorem retained_checks_noConflict_from_ordinary_forest {O J : Type*}
    (E : Enrollment) (T : ResourceForest Edge) (core : Finset Edge)
    (entries : J → Finset Edge) (owner : O → J)
    (kind : O → Offer) (focus : O → Edge) (trace : List O)
    (enrolled : Finset ℕ)
    (hRoot : ∀ j a, a ∈ entries j → T.outsideRoot core a)
    (hEntryDis : ∀ j k, j ≠ k → Disjoint (entries j) (entries k))
    (hInside : ∀ o ∈ trace, focus o ∈ T.callFootprint core (entries (owner o)))
    (hSlot : ∀ o ∈ trace, ∀ p ∈ trace, owner o = owner p →
      focus o = focus p → kind o = kind p → o = p)
    (hFocus : ∀ o ∈ trace, focus o ∈ faceEdges (kind o))
    (hEndpoint : ∀ o ∈ trace, (focus o).1 ∈ enrolled ∧ (focus o).2 ∈ enrolled)
    (hKnown : ∀ t, faceVerts t ⊆ enrolled → faceEdges t ⊆ E.ordinary ∪ E.extra)
    (hEnabled : ∀ o ∈ trace, enabled E.seed (kind o) = true)
    (hParent : ∀ o ∈ trace, ∀ z ∈ faceVerts (kind o), 0 < E.rank z →
      faceVerts (kind o) = insert z (E.parents z) → (focus o).1 ≠ z ∧ (focus o).2 ≠ z)
    (hExclusion : ∀ o ∈ trace, faceVerts (kind o) ⊆ enrolled →
       (∃ e ∈ faceEdges (kind o), e ∈ E.extra) → ¬E.birthFace (kind o) → False) :
    NoConflict kind trace := by
  apply retained_scanner_noConflict E enrolled kind focus trace hFocus hEndpoint hKnown hEnabled _ hParent hExclusion
  intro o ho p hp hF hK
  have hJ : owner o = owner p := by
    by_contra hn
    have hd := T.disjoint_call_footprints core (entries (owner o)) (entries (owner p))
      (hRoot _) (hRoot _) (hEntryDis _ _ hn)
    exact Set.disjoint_left.mp hd (hInside o ho) (hF.symm ▸ hInside p hp)
  exact hSlot o ho p hp hJ hF hK

end JSP960.BookJointSurvival

