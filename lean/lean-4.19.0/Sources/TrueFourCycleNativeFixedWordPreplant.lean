module

public import TrueFourCycleNativeOldPaidGeometry
@[expose] public section

/-! The retained old seed is a function of the *recorded words*,
not of unrecorded past sweeps. A fixed code can therefore choose
one banned physical catalogue before testing its clock section. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {m : ℕ} {os : List Offer} {ban : Finset Offer}

theorem registeredPortWord_ancestor_has_suffix
    (L : BirthLog m) {f : Edge} {w : List (OfferType (trimOffers os ban))}
    (hw : RegisteredPortWord L ban f w) :
    ∀ e, Relation.ReflTransGen L.asResourceForest.step e f →
      ∃ u,u<:+w ∧ RegisteredPortWord L ban e u := by
  classical
  induction hw with
  | @root f hSeed =>
    intro e h
    rcases h.cases_tail with rfl|⟨q,hA,hB⟩
    · exact ⟨[],⟨[],rfl⟩,.root hSeed⟩
    · have hNone : L.resourceParent f=none := by
        unfold BirthLog.resourceParent
        rw [dite_eq_right]
        rintro ⟨⟨i,b⟩,he⟩
        change L.bornEdge i b=f at he
        exact L.bornEdge_not_seed i b (he.symm ▸ hSeed)
      have hStep := hB.2.2
      change L.resourceParent f=some q at hStep
      rw [hNone] at hStep
      contradiction
  | @born i b u w hShape hW ih =>
    intro e h
    rcases h.cases_tail with rfl|⟨q,hA,hB⟩
    · exact ⟨u::w,⟨[],rfl⟩,.born i b u hShape hW⟩
    · have hP := hB.2.2
      change L.resourceParent (L.bornEdge i b)=some q at hP
      have hShow : L.resourceParent (L.bornEdge i b)=some (edge (L.parent i false) (L.parent i true)) :=
        L.resourceParent_birth i b
      have hQ := Option.some.inj (hShow.symm.trans hP)
      obtain ⟨v,hSuffix,hReg⟩ := ih _ (hQ.symm ▸ hA)
      exact ⟨v,hSuffix.trans (List.suffix_cons u w),hReg⟩

theorem registered_word_faces_inside_retained
    (L : BirthLog m) (M : Finset Edge) (hClean : L.extra=∅)
    {e : Edge} {w : List (OfferType (trimOffers os ban))}
    (hw : RegisteredPortWord L ban e w) (hRet : e∈L.asResourceForest.retain M) :
    ∀ T∈w,faceEdges T.val⊆preplantRetainedPairs L (L.retainedBirths M) := by
  classical
  induction hw with
  | root => simp
  | @born i b u w hShape hOld ih =>
    intro T hT
    rcases List.mem_cons.mp hT with rfl|hT
    · exact actual_retained_birth_parent_face_inside L M hClean i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hRet⟩) _ hShape
    · exact ih (L.asResourceForest.retain_closed M _ hRet _ (L.resourceParent_birth i b)) _ hT

def fixedWordPreplant (seed M : Finset Edge) (w : Edge→List (OfferType (trimOffers os ban))) :
    Finset Edge := by
  classical exact seed∪M.biUnion (fun q=>(w q).toFinset.biUnion (fun T=>faceEdges T.val))

set_option maxHeartbeats 2600000 in
theorem clean_retained_preplant_eq_fixed_word_union
    (L : BirthLog m) (M : Finset Edge) (hClean : L.extra=∅)
    (w : Edge→List (OfferType (trimOffers os ban)))
    (hw : ∀ q∈M,RegisteredPortWord L ban q (w q)) :
    preplantRetainedPairs L (L.retainedBirths M)=fixedWordPreplant L.seed M w := by
  classical
  ext e
  constructor
  · intro he
    rcases Finset.mem_union.mp he with hS|hNew
    · exact Finset.mem_union_left _ hS
    · obtain ⟨⟨i,b⟩,hi,heq⟩ := Finset.mem_image.mp hNew
      change L.bornEdge i b=e at heq
      obtain ⟨a,ha⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hi).1).2
      obtain ⟨_,q,hQ,hPath⟩ := Finset.mem_filter.mp ha
      obtain ⟨u,hu,hReg⟩ := registeredPortWord_ancestor_has_suffix L (hw q hQ) _ hPath
      generalize hF : L.bornEdge i a=f at hReg
      cases hReg with
      | root hSeed =>
        exact (L.bornEdge_not_seed i a (hF.symm ▸ hSeed)).elim
      | @born j d T ts hShape hAnc =>
        have hInj : (i,a)=(j,d) := L.birth_code_injective hF
        have hIJ : i=j := congrArg Prod.fst hInj
        subst j
        have hT : T∈w q := by
          obtain ⟨rest,hrest⟩ := hu
          rw [←hrest]
          exact List.mem_append_right _ List.mem_cons_self
        have hEdge : e∈faceEdges T.val := by
          rw [L.birthFace_edges i hShape,←heq]
          cases b <;> simp
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨q,hQ,Finset.mem_biUnion.mpr ⟨T,List.mem_toFinset.mpr hT,hEdge⟩⟩)
  · intro he
    rcases Finset.mem_union.mp he with hS|hNew
    · exact Finset.mem_union_left _ hS
    · obtain ⟨q,hQ,hFaces⟩ := Finset.mem_biUnion.mp hNew
      obtain ⟨T,hT,hE⟩ := Finset.mem_biUnion.mp hFaces
      have hReg := hw q hQ
      have hRet : q∈L.asResourceForest.retain M := Finset.mem_filter.mpr
        ⟨hReg.node_in_enrolled_host L ban,q,hQ,.refl⟩
      exact registered_word_faces_inside_retained L M hClean hReg hRet _ (List.mem_toFinset.mp hT) hE

end
end JSP960.TrueFourCycle

