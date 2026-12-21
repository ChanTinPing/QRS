module

public import RemovalTerminalLawEarlyTrackingBFLOuterPhysical
public import RemovalTerminalLawEarlyTrackingBFLCovariance
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

noncomputable def bflRoleNumerator (s : LadderState) (h : 1≤s.last) (N : ℕ)
    (a b : Fin N) (T : Finset Offer) (g : Graph) (ed : Edge) : ℝ :=
  ∑ f∈liveRootedExtensions (bflEmbeddingRoster s h N a b) (bflTestEdges s) g,
    ((trackingWedges T g (canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2))).card:ℝ)

noncomputable def bflRoleOverlap (s : LadderState) (h : 1≤s.last) (N : ℕ)
    (a b : Fin N) (T : Finset Offer) (g : Graph) : ℝ :=
  extensionOverlapRank (bflEmbeddingRoster s h N a b) (bflTestEdges s) T g 2 -
    extensionOverlapRank (bflEmbeddingRoster s h N a b) (bflTestEdges s) T g 3

theorem bflRole_loss_exact (s : LadderState) (hs : LadderGood s) (N : ℕ)
    (a b : Fin N) (T : Finset Offer) (g : Graph) (hnd : g.Nodup) :
    let R := bflEmbeddingRoster s hs.1 N a b
    let S := bflTestEdges s (N:=N)
    (∑ u∈liveProposals T g,rootedExtLoss R S g u)=
      (∑ ed∈s.edges,bflRoleNumerator s hs.1 N a b T g ed)-bflRoleOverlap s hs.1 N a b T g := by
  classical
  let R := bflEmbeddingRoster s hs.1 N a b
  let S := bflTestEdges s (N:=N)
  let W := liveRootedExtensions R S g
  let c e := ((trackingWedges T g e).card:ℝ)
  have H := rootedExtension_drift_numerator R S T g hnd
  have Hswap := extensionSum_incidence R S g c
  rw [←Hswap] at H
  change (∑ u∈liveProposals T g,rootedExtLoss R S g u)=_
  unfold rootedExtLoss rootedExtCount
  rw [H]
  have he : (∑ f∈W,∑ e∈S f,c e)=∑ ed∈s.edges,bflRoleNumerator s hs.1 N a b T g ed := by
    unfold bflRoleNumerator
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f hf
    let I (e : Edge) := canonicalEdge (bflVertex s f e.1) (bflVertex s f e.2)
    have hI : Set.InjOn I ↑s.edges := Finset.card_image_iff.mp
      (bflRootedCopies_test_edge_count s hs.1 N a b g hs f hf)
    change (∑ e∈s.edges.image I,c e)=∑ e∈s.edges,c (I e)
    rw [Finset.sum_image]
    exact fun _ hx _ hy hxy => hI hx hy hxy
  rw [he]
  unfold bflRoleOverlap
  ring

theorem bflRole_overlap_budget (s : LadderState) (hs : LadderGood s) (N : ℕ)
    (a b : Fin N) (T : Finset Offer) (g : Graph) :
    0≤bflRoleOverlap s hs.1 N a b T g ∧
      bflRoleOverlap s hs.1 N a b T g≤
        (bflRootedCopies s hs.1 N a b g:ℝ)*(s.edges.card.choose 2:ℝ) :=
  extension_overlap_budget _ _ T g s.edges.card
    (bflRootedCopies_test_edge_count s hs.1 N a b g hs)

set_option maxHeartbeats 900000 in
/-- Exact actual BFL equation (5.6) before using the respective
initial/interior/boundary edge estimates. The shared role keeps its
sign and the new role carries the deterministic ratio correction. -/
theorem bflRole_signed_centered_exact (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hsub : s.edges⊆t.edges) (N : ℕ) (a b : Fin N) (T : Finset Offer)
    (g : Graph) (hnd : g.Nodup) (hQ : (liveProposals T g).Nonempty)
    (q q' : ℝ) :
    let W (G : Graph) := (bflRootedCopies t ht.1 N a b G:ℝ)
    let B (G : Graph) := (bflRootedCopies s hs.1 N a b G:ℝ)
    let RT ed := bflRoleNumerator t ht.1 N a b T g ed
    let RS ed := bflRoleNumerator s hs.1 N a b T g ed
    let Q := ((liveProposals T g).card:ℝ)
    let O := bflRoleOverlap t ht.1 N a b T g-q'*bflRoleOverlap s hs.1 N a b T g
    (∑ u∈liveProposals T g,((W (removeOffer g u)-q'*B (removeOffer g u))-(W g-q*B g)))/Q=
      -((∑ ed∈s.edges,(RT ed-q'*RS ed))+(∑ ed∈t.edges \ s.edges,RT ed))/Q+
        (q-q')*B g+O/Q := by
  classical
  let W (G : Graph) := (bflRootedCopies t ht.1 N a b G:ℝ)
  let B (G : Graph) := (bflRootedCopies s hs.1 N a b G:ℝ)
  let RT ed := bflRoleNumerator t ht.1 N a b T g ed
  let RS ed := bflRoleNumerator s hs.1 N a b T g ed
  let Q := ((liveProposals T g).card:ℝ)
  let OT := bflRoleOverlap t ht.1 N a b T g
  let OS := bflRoleOverlap s hs.1 N a b T g
  have hQ' : 0<Q := by
    change (0:ℝ)<(liveProposals T g).card
    exact_mod_cast Finset.card_pos.mpr hQ
  have hW := bflRole_loss_exact t ht N a b T g hnd
  have hB := bflRole_loss_exact s hs N a b T g hnd
  change (∑ u∈liveProposals T g,(W g-W (removeOffer g u)))=(∑ ed∈t.edges,RT ed)-OT at hW
  change (∑ u∈liveProposals T g,(B g-B (removeOffer g u)))=(∑ ed∈s.edges,RS ed)-OS at hB
  have hSplit : (∑ ed∈t.edges,RT ed)=(∑ ed∈s.edges,RT ed)+∑ ed∈t.edges \ s.edges,RT ed := by
    rw [←Finset.sum_union (Finset.disjoint_sdiff : Disjoint s.edges (t.edges \ s.edges)),
      Finset.union_sdiff_of_subset hsub]
  change (∑ u∈liveProposals T g,((W (removeOffer g u)-q'*B (removeOffer g u))-(W g-q*B g)))/Q=
      -((∑ ed∈s.edges,(RT ed-q'*RS ed))+(∑ ed∈t.edges \ s.edges,RT ed))/Q+
        (q-q')*B g+(OT-q'*OS)/Q
  have heq (u : Offer) : (W (removeOffer g u)-q'*B (removeOffer g u))-(W g-q*B g)=
      -(W g-W (removeOffer g u))+q'*(B g-B (removeOffer g u))+(q-q')*B g := by ring
  simp_rw [heq]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,hW,hB,hSplit,Finset.sum_sub_distrib,←Finset.mul_sum]
  change _ = _
  field_simp [hQ'.ne']
  ring

end JSP960.RemovalTerminalLaw
