module

public import RemovalTerminalLawEarlyTrackingBFLRoleWeights
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

set_option maxHeartbeats 2000000 in
/-- Put all shared-role and terminal-role estimates into the exact one-step
formula. The discretization of the changing predecessor scale is isolated
separately from signed feedback and overlap. -/
theorem bflRole_conditional_drift_assembly
    (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hsub : s.edges⊆t.edges) (N : ℕ) (a b : Fin N) (T : Finset Offer)
    (g : Graph) (hnd : g.Nodup) (hQ : (liveProposals T g).Nonempty)
    (q q' κ : ℝ) (F E : Edge→ℝ) :
    let W (G : Graph) := (bflRootedCopies t ht.1 N a b G:ℝ)
    let B (G : Graph) := (bflRootedCopies s hs.1 N a b G:ℝ)
    let RT ed := bflRoleNumerator t ht.1 N a b T g ed
    let RS ed := bflRoleNumerator s hs.1 N a b T g ed
    let Q := ((liveProposals T g).card:ℝ)
    let X := W g-q*B g
    let Δ := (∑ u∈liveProposals T g,((W (removeOffer g u)-q'*B (removeOffer g u))-(W g-q*B g)))/Q
    let O := bflRoleOverlap t ht.1 N a b T g-q'*bflRoleOverlap s hs.1 N a b T g
    let D := ((q-q')-κ*((t.edges \ s.edges).card:ℝ)*q/Q)*B g
       +(q'-q)*(∑ ed∈s.edges,RS ed)/Q+O/Q
    (∀ ed∈s.edges, |RT ed-q*RS ed-κ*X|≤E ed) →
    (∀ ed∈t.edges \ s.edges, |RT ed-κ*W g-F ed|≤E ed) →
    |Δ - (-(κ*(t.edges.card:ℝ)*X + ∑ ed∈t.edges \ s.edges,F ed)/Q+D)|≤
      (∑ ed∈t.edges,E ed)/Q := by
  classical
  dsimp only
  intro hS hT
  let W := (bflRootedCopies t ht.1 N a b g:ℝ)
  let B := (bflRootedCopies s hs.1 N a b g:ℝ)
  let RT ed := bflRoleNumerator t ht.1 N a b T g ed
  let RS ed := bflRoleNumerator s hs.1 N a b T g ed
  let Q := ((liveProposals T g).card:ℝ)
  let U := t.edges \ s.edges
  have hq : 0<Q := by
    change (0:ℝ)<(liveProposals T g).card
    exact_mod_cast Finset.card_pos.mpr hQ
  have hI := Finset.disjoint_sdiff (s:=s.edges) (t:=t.edges)
  have hUnion : s.edges ∪ U=t.edges := Finset.union_sdiff_of_subset hsub
  have hCard : (t.edges.card:ℝ)=(s.edges.card:ℝ)+(U.card:ℝ) := by
    rw [←hUnion,Finset.card_union_of_disjoint hI,Nat.cast_add]
  have hES :
      |∑ ed∈s.edges,(RT ed-q*RS ed-κ*(W-q*B))|≤∑ ed∈s.edges,E ed :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hS)
  have hET :
      |∑ ed∈U,(RT ed-κ*W-F ed)|≤∑ ed∈U,E ed :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hT)
  have hEq := bflRole_signed_centered_exact s t hs ht hsub N a b T g hnd hQ q q'
  dsimp only at hEq
  rw [hEq]
  have hA := (abs_add_le (∑ ed∈s.edges,(RT ed-q*RS ed-κ*(W-q*B)))
      (∑ ed∈U,(RT ed-κ*W-F ed))).trans (add_le_add hES hET)
  rw [←Finset.sum_union hI,hUnion] at hA
  refine (show _ = |((∑ ed∈s.edges,(RT ed-q*RS ed-κ*(W-q*B)))+
      (∑ ed∈U,(RT ed-κ*W-F ed)))/Q| from ?_).le.trans ?_
  · rw [←abs_neg]
    congr 1
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    rw [hCard]
    dsimp only [RT,RS,W,B,Q,U]
    ring
  · rw [abs_div,abs_of_pos hq]
    exact div_le_div_of_nonneg_right hA hq.le

end JSP960.RemovalTerminalLaw
