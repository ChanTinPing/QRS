module

public import BookPrivateCavitySameMStaticTrueDegreeGateBranchPartition
public import BookPrivateCavitySameMStaticTrueDegreeGateZeroScan
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_masked_word_membership (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (mask : Offer→Bool) (A : List Offer) (hA : ∀ t∈A,t∈s.roster)
    (G : Finset Edge) (hG : G⊆s.graph.toFinset) (e : Edge) (he : e∈s.graph) :
    e∈degreeGateSetScan mask A G ↔
      degreeGateResourceCode s hs e∈degreeGateWordScan (degreeGatePaintEdge s.φ (0,1))
        ((A.filter mask).map (degreeGateCandidateCode s hs)) (G.image (degreeGateResourceCode s hs)) := by
  let f := degreeGateResourceCode s hs
  let c := degreeGateCandidateCode s hs
  let R := A.filter mask
  have hR (t : Offer) (ht : t∈R) := hA t (List.mem_filter.mp ht).1
  have hTrans := degree_gate_wordscan_transport f c (degreeGatePaintEdge s.φ (0,1)) R s.graph.toFinset G
    (degree_gate_resource_code_inj s hs) hG (fun t ht=>⟨by
        intro r hr
        exact List.mem_toFinset.mpr (eligible_iff_edges.mp (s.live t (hR t ht)) r (List.mem_toFinset.mp hr)),
      degree_gate_code_incidence s hs t (hR t ht)⟩)
  have hFilter := degree_gate_scan_filter mask (fun _=>true) A G
  simp only [Bool.and_true] at hFilter
  rw [hFilter]
  change e∈degreeGateSetScan (fun _=>true) R G ↔ f e∈_
  rw [←hTrans]
  refine ⟨mem_image_of_mem f,?_⟩
  intro H
  obtain ⟨r,hr,hEq⟩ := mem_image.mp H
  have hR := hG (degree_gate_setscan_subset _ _ _ hr)
  exact (degree_gate_resource_code_inj s hs hR (List.mem_toFinset.mpr he) hEq) ▸ hr

/-- Exact scan for one child of a suppressed parent. The earlier
physical tape can include arbitrary offers outside this subtree:
their presence does not affect the child. -/
theorem degree_gate_child_prefix_scan (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (mask : Offer→Bool) (A : List Offer) (hA : ∀ t∈A,t∈s.roster)
    (G : Finset Edge) (hG : G⊆s.graph.toFinset)
    (t : Offer) (ht : t∈s.roster) (hOff : mask t=false)
    (e : Edge) (he : e∈s.graph) (hChild : degreeGateBirthChild t e) :
    let f := degreeGateResourceCode s hs
    let F := degreeGateCandidateCode s hs
    let R := (A.filter mask).map F
    let W := f e
    e∈degreeGateSetScan mask A G ↔
      W∈degreeGateWordScan (degreeGatePaintEdge s.φ (0,1))
        (R.filter (fun q=>decide (List.IsPrefix W q.1)))
        ((G.image f).filter (fun q=>List.IsPrefix W q)) := by
  intro f F R W
  rw [degree_gate_masked_word_membership s hs mask A hA G hG e he]
  have hParent : F t∉R := by
    intro HH
    obtain ⟨q,hq,hEq⟩ := List.mem_map.mp HH
    obtain ⟨hqA,hqOn⟩ := List.mem_filter.mp hq
    have hqt := degree_gate_candidate_code_inj s hs (hA q hqA) ht hEq
    simp [hqt,hOff] at hqOn
  have hW : W = (F t).1++[((F t).2,degreeGatePaintEdge s.φ e)] := by
    unfold W f F degreeGateResourceCode degreeGateCandidateCode
    rw [dite_eq_left he,dite_eq_left ht,degree_gate_birth_address_of_known s hs t ht e he hChild]
    rfl
  have hI := degree_gate_wordscan_child_component (degreeGatePaintEdge s.φ (0,1))
    (F t).1 (F t).2 (degreeGatePaintEdge s.φ e) R (by simpa using hParent)
  have hB : ∀ u,List.IsPrefix ((F t).1++[((F t).2,degreeGatePaintEdge s.φ e)]) u →
      (u∈G.image f ↔ u∈(G.image f).filter (fun q=>List.IsPrefix W q)) := by
    intro u hu
    have hu' : List.IsPrefix W u := hW.symm ▸ hu
    simp [hu']
  have hAt := hI (G.image f) _ hB W (by rw [←hW])
  simpa only [←hW] using hAt
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
