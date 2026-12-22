module

public import TrueFourCycleLongInjectiveRawSharedAnchor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Recover the entire physical footprint without presupposing the
common anchor. The first known birth is shared, but either child can
start each arm. -/
theorem longInjective_raw_local_footprint
    (T : Finset Offer) (e l r : Edge) (t : Offer) (A B : DegreeGateWord)
    (he : e∈t.edges) (hl : l∈t.edges) (hr : r∈t.edges)
    (hA : degreeGateAllowedWord T l (some t) A) (hB : degreeGateAllowedWord T r (some t) B) :
    offNativePairFootprint e ((t,l)::A) ((t,r)::B)=
      faceVerts t∪(longInjectiveRawBirths l A).toFinset∪(longInjectiveRawBirths r B).toFinset := by
  have hE := face_edge_endpoints (mem_faceEdges.mpr he)
  have hL := face_edge_endpoints (mem_faceEdges.mpr hl)
  have hR := face_edge_endpoints (mem_faceEdges.mpr hr)
  have hAA := off_native_raw_forward_face_footprint T A l (some t) hA
  have hBB := off_native_raw_forward_face_footprint T B r (some t) hB
  unfold offNativePairFootprint longInjectiveRawBirths
  simp only [offRawFaceVerts]
  ext z
  have Ha := congrArg (fun F : Finset ℕ=>z∈F) hAA
  have Hb := congrArg (fun F : Finset ℕ=>z∈F) hBB
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,eq_iff_iff] at *
  have E : z=e.1∨z=e.2→z∈faceVerts t := by rintro (rfl|rfl); exacts [hE.1,hE.2]
  have L : z=l.1∨z=l.2→z∈faceVerts t := by rintro (rfl|rfl); exacts [hL.1,hL.2]
  have R : z=r.1∨z=r.2→z∈faceVerts t := by rintro (rfl|rfl); exacts [hR.1,hR.2]
  by_cases ht : z∈faceVerts t
  · simp only [ht,true_or,or_true]
  simp only [mt L ht,mt R ht,false_or] at Ha Hb
  simp only [mt E ht,ht,false_or,Ha,Hb]

/-- Zero defect on the actual local roster forces protected, disjoint
birth labels. This is the reverse implication of the forward footprint
count; it cannot be assumed from the number of arms alone. -/
theorem longInjective_raw_local_protected (T : Finset Offer) (e l r : Edge) (t : Offer)
    (A B : DegreeGateWord)
    (he : e∈t.edges) (hl : l∈t.edges) (hr : r∈t.edges)
    (hA : degreeGateAllowedWord T l (some t) A) (hB : degreeGateAllowedWord T r (some t) B)
    (hZero : (offNativePairFootprint e ((t,l)::A) ((t,r)::B)).card=3+A.length+B.length) :
    longInjectiveProtectedArms (faceVerts t) (longInjectiveRawBirths l A)
      (longInjectiveRawBirths r B) := by
  let X := longInjectiveRawBirths l A
  let Y := longInjectiveRawBirths r B
  let L := (faceVerts t).toList++X++Y
  have hx : X.length=A.length := by simp [X,longInjectiveRawBirths]
  have hy : Y.length=B.length := by simp [Y,longInjectiveRawBirths]
  have hEq : L.toFinset.card=L.length := by
    unfold L
    rw [List.toFinset_append,List.toFinset_append,Finset.toList_toFinset,
      List.length_append,List.length_append,Finset.length_toList,faceVerts_card,hx,hy,
      ←longInjective_raw_local_footprint T e l r t A B he hl hr hA hB]
    exact hZero
  have hN : L.Nodup := by
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp hEq
  obtain ⟨hLeft,hY,hDisY⟩ := List.nodup_append'.mp hN
  obtain ⟨_,hX,hDisX⟩ := List.nodup_append'.mp hLeft
  refine ⟨hX,hY,fun u hu hU=>?_ ,fun u hu hU=>?_ ,List.disjoint_left.mpr ?_⟩
  · exact List.disjoint_left.mp hDisX (Finset.mem_toList.mpr hU) hu
  · exact List.disjoint_left.mp hDisY (List.mem_append_left X (Finset.mem_toList.mpr hU)) hu
  · intro u hu hv
    exact List.disjoint_left.mp hDisY (List.mem_append_right _ hu) hv

theorem longInjective_anchor_is_initial_face (l : Edge) (t : Offer)
    (hl : l∈t.edges) (u : ℕ) (hA : endpointOf l u) : u∈faceVerts t := by
  obtain ⟨h1,h2⟩ := face_edge_endpoints (mem_faceEdges.mpr hl)
  rcases hA with h|h
  · exact h ▸ h1
  · exact h ▸ h2

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
