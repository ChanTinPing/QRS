module

public import TrueFourCycleNativeTwoActiveMismatchChart
@[expose] public section

/-! The omitted parent of an old paid two-spoke caller is also
inside the retained induced support: its pivot is an ancestor
of the retained birth, not a new separately paid host edge. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section
variable {g : Graph} {os : List Offer} {m : ℕ}

theorem actual_retained_resource_in_preplanted
    (L : BirthLog m) (M : Finset Edge) (hClean : L.extra=∅)
    {e : Edge} (he : e∈L.asResourceForest.retain M) :
    e∈preplantRetainedPairs L (L.retainedBirths M) := by
  classical
  have hNode : e∈within L.enrolled L.host := (Finset.mem_filter.mp he).1
  rw [←L.enrolled_partition,hClean,Finset.union_empty] at hNode
  rcases Finset.mem_union.mp hNode with hS|hB
  · exact Finset.mem_union_left _ hS
  · obtain ⟨⟨i,b⟩,_,hE⟩ := Finset.mem_image.mp hB
    change L.bornEdge i b=e at hE
    have hI : i∈L.retainedBirths M :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hE.symm ▸ he⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,b),
      Finset.mem_product.mpr ⟨hI,Finset.mem_univ _⟩,hE⟩)

theorem actual_retained_birth_parent_face_inside
    (L : BirthLog m) (M : Finset Edge) (hClean : L.extra=∅)
    (i : Fin m) (hi : i∈L.retainedBirths M) (T : Offer)
    (hShape : faceVerts T=L.birthVertices i) :
    faceEdges T⊆preplantRetainedPairs L (L.retainedBirths M) := by
  classical
  obtain ⟨b,hb⟩ := (Finset.mem_filter.mp hi).2
  have hPrev := L.asResourceForest.retain_closed M _ hb _ (L.resourceParent_birth i b)
  have hp := actual_retained_resource_in_preplanted L M hClean hPrev
  intro e he
  rw [L.birthFace_edges i hShape] at he
  rcases Finset.mem_insert.mp he with rfl|he
  · exact hp
  · rcases Finset.mem_insert.mp he with rfl|he
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i,false),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩)
    · obtain rfl := Finset.mem_singleton.mp he
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i,true),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩)

theorem older_registered_parent_is_in_same_preplant
    (L : BirthLog m) (ban : Finset Offer) (M : Finset Edge) (hClean : L.extra=∅)
    (e f : Edge) (u : OfferType (trimOffers os ban)) (w word : List (OfferType (trimOffers os ban)))
    (he : RegisteredPortWord L ban e (u::w)) (hf : RegisteredPortWord L ban f word)
    (hSuffix : u::w<:+word) (hRet : f∈L.asResourceForest.retain M) :
    faceEdges u.val⊆preplantRetainedPairs L (L.retainedBirths M) := by
  classical
  obtain ⟨i,b,hE,hI⟩ := he.retained_birth_of_nonempty_suffix L ban M hf (by simp) hSuffix hRet
  cases he with
  | born j b' u' hShape _ =>
    have h : (j,b')=(i,b) := L.birth_code_injective hE
    have heq : j=i := congrArg Prod.fst h
    exact actual_retained_birth_parent_face_inside L M hClean j (heq.symm ▸ hI) _ hShape

end
end JSP960.TrueFourCycle

