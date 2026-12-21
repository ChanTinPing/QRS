module

public import TrueFourCycleNativeActualPrototypeWords
public import TrueFourCycleNativePredictableLogicalScope
@[expose] public section

/-! A retained old resource is not just a possible word in the
birth forest: its prototype ends in a specific marked read in its
original real job. A just-born resource may lack a child scan, but
its incoming offer was already queried in that very job. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer}

set_option maxHeartbeats 2900000 in
theorem actual_old_resource_has_bounded_word_with_literally_read_end
    {Root : Type*} {B M : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (xs : List (Action (Call Root g os B) (Address Root g os B)))
    (roots : Set (Call Root g os B))
    (h : Chronology (actualPresentation Root g os B hinit) seen xs) (hc : Causal nextCall (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen xs=∅)
    (hBound : ∀ c o,Action.invoke c o∈xs→c.history.back.length<M)
    (hBlocks : ∀ c o,Action.invoke c o∈xs→∃ r localTrace,
      localTrace⊆xs ∧ (physicalCall r).focus⊆seed ∧ r.history.back=[] ∧
      r.parent=none ∧ Causal nextCall ({r},∅) localTrace ∧ Action.invoke c o∈localTrace)
    (hB : 0<B)
    (hUntruncated : ∀ c o,Action.invoke c o∈xs→c.history.back.length<B) :
    let P := actualPresentation Root g os B hinit
    let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset := fun e he=>
      List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
    let hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
    let L := h.birthLog P hHost hCanon hSeed
    ∀ e∈L.asResourceForest.nodes,∃ w : List (OfferType (trimOffers os ban)),
      RegisteredPortWord L ban e w ∧ w.length≤M ∧
      (w=[] ∨ ∃ tag : HostEdge g,OldPrivateReadWord seed ban tag xs w.reverse) := by
  classical
  intro P hHost hSeed L
  have hEx : L.extra=∅ := (h.extraSnapshot_eq P hHost hCanon hSeed).symm.trans hClean
  have hOrd (e : Edge) (he : e∈L.asResourceForest.nodes) : e∈L.ordinary := by
    by_contra hNo
    have hExtra : e∈L.extra := Finset.mem_sdiff.mpr ⟨he,hNo⟩
    simp [hEx] at hExtra
  intro e he
  rcases Finset.mem_union.mp (hOrd e he) with hRoot|hBirth
  · exact ⟨[],.root hRoot,by simp,Or.inl rfl⟩
  · obtain ⟨⟨i,b⟩,_,hE⟩ := Finset.mem_image.mp hBirth
    have hE' : e=L.bornEdge i b := hE.symm
    let T := actualBirthType hinit seen xs i
    have hT : faceVerts T=L.birthVertices i := canonical_actual_birth_verts hinit hHost h hCanon hSeed i
    let v := (firstIntroductions seen (timelineVisits P xs)).get i
    have hv : v∈firstIntroductions seen (timelineVisits P xs) := List.get_mem _ _
    obtain ⟨u,w,c,o,hX,hV,_⟩ := firstIntro_actual_birth P hv
    have hO : Action.invoke c o∈xs := hX.symm ▸ List.mem_append_right u List.mem_cons_self
    have hCat : o∈P.catalog c := (h.invoked_face_known P hO).1
    have ho : P.kind o=T := by
      change P.kind o=v.face
      rw [hV,(visit_spec P hCat).1]
    have hOff : ¬faceEdges (P.kind o)⊆seed := by
      intro hS
      apply L.bornEdge_not_seed i b
      apply hS
      rw [ho,L.birthFace_edges i hT]
      cases b <;> simp [BirthLog.bornEdge]
    obtain ⟨j,hJ,hPiv,_⟩ := clean_noncore_invocation_has_birth_step P hHost h hc hCanon hAll hRoots
      os.toFinset (fun _=>List.mem_toFinset.mpr) hClean c o hO hOff
    have hj : j=i := L.birthVertices_injective (hJ.symm.trans ((congrArg faceVerts ho).trans hT))
    subst j
    obtain ⟨r,ys,hy,hR,hRW,hRP,hCa,hIO⟩ := hBlocks c o hO
    have hRead := invoke_member_keeps_caller_read hCa hIO
    have hCanonWord := (actual_clean_caller_has_canonical_word hinit h hc hy hCanon hAll hRoots
      ban hBan hClean r hR hRW hCa (fun c o hh=>hUntruncated c o (hy hh)) c o hRead).1
    have hOff' : o.2.val∉ban :=
      fun hIn=>hOff ((hBan _ (List.mem_toFinset.mp o.2.property)).mp hIn)
    let u := trimmedPresentType ban o.2 hOff'
    have hu : faceVerts u.val=L.birthVertices i := hJ
    refine ⟨u::ordinaryPrivateTail ban c.history.back,?_,?_,?_⟩
    · rw [hE']
      exact .born i b u hu (hCanonWord _ hPiv)
    · simp only [List.length_cons]
      have hL := ordinaryPrivateTail_length_le ban c.history.back
      have hD := hBound c o hO
      omega
    · right
      obtain ⟨tag,hTag,_⟩ := actual_old_offcore_clock_has_predictable_origin hinit h hc hy hCanon hAll
        hRoots ban hBan hClean r hR ⟨hRW,hRP⟩ hCa hB
        (fun c o h=>hUntruncated c o (hy h)) hRead hOff'
      refine ⟨tag,c,o,hy hRead,hOff',hTag,?_⟩
      have he : o.1=c := (catalog_mem.mp hCat).1
      rw [private_read_word_eq,List.reverse_cons,he]
      rfl

end
end JSP960.TrueFourCycle

