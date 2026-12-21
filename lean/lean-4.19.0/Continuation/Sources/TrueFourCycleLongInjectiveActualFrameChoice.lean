module

public import TrueFourCycleLongInjectivePhysicalForkRoles
public import TrueFourCycleLongInjectivePhysicalFrameFull
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The finite six physical role choices are the actual start spokes
of the frame. The proof does not assign an extra orientation to the
seam, or an independent choice of old labels. -/
def longInjective_actual_frame_choice
    (N k : ℕ) (G : Graph) (e f : CutEdge G)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hSort : ∀ e∈G.toFinset,e.1<e.2)
    (t : CutFace (liveProposals (physicalCompleteOffers N) G))
    (hFace : f.val∈t.val.edges)
    (D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G)))
    (hLen : D.length=k)
    (hD : offNativeTrunkChain (fun _ hq=>(mem_filter.mp hq).2) f D e)
    (hNo : ∀ j,¬offFreshActualBadLabelAt (f,faceVerts t.val) (D.map OffNativeTrunkStep.move) j)
    (q : ↥(longInjectiveActualForkRoles f.val t.val)) :
    LongInjectiveFixedFrame N k G e D := by
  let u := q.val.2.2
  let a := q.val.1
  let b := q.val.2.1
  have hQ := (longInjective_actual_fork_roles_mem f.val t.val q.val).mp q.property
  have hA : a∈t.val.edges := List.mem_toFinset.mp (mem_erase.mp hQ.1).2
  have hB : b∈t.val.edges := List.mem_toFinset.mp (mem_erase.mp hQ.2.1).2
  have hLA : a∈G := longInjective_true_offer_edge_live N G t.val t.property a hA
  have hLB : b∈G := longInjective_true_offer_edge_live N G t.val t.property b hB
  have hx : endpointOf a u := by simpa [longInjectiveEdgeEnds,endpointOf,u,a,b,eq_comm] using hQ.2.2.1
  have hy : endpointOf b u := by simpa [longInjectiveEdgeEnds,endpointOf,u,a,b,eq_comm] using hQ.2.2.2
  let x := offEndpoint u a
  let y := offEndpoint u b
  have hxE : edge u x=a := (star_edge_offEndpoint u a (hSort _ (List.mem_toFinset.mpr hLA)) hx).1
  have hyE : edge u y=b := (star_edge_offEndpoint u b (hSort _ (List.mem_toFinset.mpr hLB)) hy).1
  have hSubA : longInjectiveEdgeEnds a⊆faceVerts t.val := by
    intro v hv
    have H := face_edge_endpoints (mem_faceEdges.mpr hA)
    simp only [longInjectiveEdgeEnds,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    exacts [H.1,H.2]
  have hSubB : longInjectiveEdgeEnds b⊆faceVerts t.val := by
    intro v hv
    have H := face_edge_endpoints (mem_faceEdges.mpr hB)
    simp only [longInjectiveEdgeEnds,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    exacts [H.1,H.2]
  have h0 := (longInjective_original_noBad_iff f (faceVerts t.val)
    (D.map OffNativeTrunkStep.move)).mp hNo
  exact
    { pivot := f, birth := t, anchor := u, leftStart := x, rightStart := y
      pivotInComplete := hComp f.property
      pivotInBirth := hFace
      leftChild := hxE.symm ▸ hQ.1
      rightChild := hyE.symm ▸ hQ.2.1
      anchorInBirth := hSubA hQ.2.2.1
      leftInBirth := hSubA (by rw [←hxE,longInjective_edge_ends]; simp)
      rightInBirth := hSubB (by rw [←hyE,longInjective_edge_ends]; simp)
      trunkLength := hLen, trunkChain := hD
      trunkNodup := h0.1, trunkAvoidsBirth := h0.2 }

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
