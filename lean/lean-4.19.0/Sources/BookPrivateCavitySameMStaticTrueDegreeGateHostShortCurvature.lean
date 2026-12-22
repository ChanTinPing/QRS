module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostMarkOrder
public import BookPrivateCavitySameMStaticTrueDegreeGateHostNativeCoefficient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def degreeGatePhysicalTauRoster (N d : ℕ) (G : Graph) (e : Edge) (t : Offer) :=
  (univ : Finset ↥(degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) d e none)).filter
    fun x => x.1.2=t

def degreeGatePhysicalRootMarks (N d : ℕ) (G : Graph) (e : Edge) (t : Offer) :=
  degreeGateTwoMarks (degreeGatePhysicalTauRoster N d G e t).toList

def degreeGateNativePositiveCount (N d : ℕ) (G : Graph) (x : DegreeGateHostMarkedObject) : ℕ :=
  (degreeGatePositiveSelected (degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) d x.1 none)
    (x.2.1.1,x.2.2) (x.2.1.2,x.2.2)).card

def degreeGatePhysicalShortMarkObjects (N d J : ℕ) (G : Graph) (e : Edge) (t : Offer) :
    Finset DegreeGateHostMarkedObject :=
  ((degreeGatePhysicalRootMarks N d G e t).map (fun z => (e,(z.1.1.1,z.2.1.1.1),t))).toFinset.filter
    (fun x => degreeGateNativePositiveCount N d G x≤J)

theorem degree_gate_physical_mark_coeff_exact
    (N d : ℕ) (G : Graph) (e : Edge) (t : Offer) (s a : ℝ)
    (z : ↥(degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) d e none) ×
      ↥(degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) d e none) ×
      List ↥(degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) d e none))
    (hz : z∈degreeGatePhysicalRootMarks N d G e t) :
    let T := liveProposals (physicalCompleteOffers N) G
    degreeGateMean (degreeGateDelta z.1 (degreeGateDelta z.2.1 (degreeGateDirectPay T d e none s))) z.2.2 ∅ a =
      degreeGateNativeMarkedCoefficient N d G s a (e,(z.1.1.1,z.2.1.1.1),t) := by
  intro T
  let L := (degreeGatePhysicalTauRoster N d G e t).toList
  have hz' : z∈degreeGateTwoMarks L := hz
  have hData := degree_gate_two_marks_roster L (Finset.nodup_toList _) z.1 z.2.1 z.2.2 hz'
  have hM := (mem_filter.mp (Finset.mem_toList.mp hData.1)).2
  have hN := (mem_filter.mp (Finset.mem_toList.mp hData.2.1)).2
  have hMv : (z.1.1.1,t)=z.1.1 := Prod.ext rfl hM.symm
  have hNv : (z.2.1.1.1,t)=z.2.1.1 := Prod.ext rfl hN.symm
  have hR := degree_gate_mark_remainder_perm L (Finset.nodup_toList _) z.1 z.2.1 z.2.2 hz'
  unfold degreeGateNativeMarkedCoefficient
  dsimp only
  change _ = (if h : (z.1.1.1,t)∈degreeGateDirectRoster T d e none then _ else _)
  rw [hMv,dite_eq_left z.1.2,hNv,dite_eq_left z.2.1.2]
  rw [degree_gate_mean_perm _ hR]
  simp [L,T,degreeGatePhysicalTauRoster]

theorem degree_gate_short_mark_object_member_sector (N d J : ℕ) (G : Graph) (e : Edge) (t : Offer)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (z : DegreeGateHostMarkedObject) (hz : z∈degreeGatePhysicalShortMarkObjects N d J G e t) :
    ∃ m∈range (J+1),∃ k∈range (m+1),∃ l∈range (m-k+1),
      z∈degreeGateNativeMarkedSector N d (k+l) (m-l) k G := by
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨hZ,hSmall⟩ := mem_filter.mp hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hZ)
  let M := x.1.1
  let P := x.2.1.1
  let L := (degreeGatePhysicalTauRoster N d G e t).toList
  have hx' : x∈degreeGateTwoMarks L := hx
  have hData := degree_gate_two_marks_roster L (Finset.nodup_toList _) x.1 x.2.1 x.2.2 hx'
  have hM := (mem_filter.mp (Finset.mem_toList.mp hData.1)).2
  have hP := (mem_filter.mp (Finset.mem_toList.mp hData.2.1)).2
  have hEq : M.2=P.2 := hM.trans hP.symm
  obtain ⟨k,hkM,hkP,hCut⟩ := degree_gate_shared_has_cut M.1 P.1
  have hCard := degree_gate_actual_fork_exact_card T d e none M P x.1.2 x.2.1.2 k hkM hkP hCut
  change degreeGateNativePositiveCount N d G (e,(M.1,P.1),t)≤J at hSmall
  unfold degreeGateNativePositiveCount at hSmall
  change (degreeGatePositiveSelected (degreeGateDirectRoster T d e none) (M.1,t) (P.1,t)).card≤J at hSmall
  have hM' : (M.1,t)=M := Prod.ext rfl hM.symm
  have hP' : (P.1,t)=P := Prod.ext rfl hP.symm
  rw [hM',hP',hCard] at hSmall
  let m := M.1.length+(P.1.length-k)
  let l := M.1.length-k
  have hm : m∈range (J+1) := mem_range.mpr (Nat.lt_succ_of_le hSmall)
  have hk : k∈range (m+1) := mem_range.mpr (by dsimp [m]; omega)
  have hl : l∈range (m-k+1) := mem_range.mpr (by dsimp [m,l]; omega)
  refine ⟨m,hm,k,hk,l,hl,mem_biUnion.mpr ⟨e,he,?_⟩⟩
  apply mem_image.mpr
  refine ⟨(M,P),mem_filter.mpr ⟨Finset.mem_product.mpr ⟨x.1.2,x.2.1.2⟩,?_,hEq,?_,?_,hCut⟩,?_⟩
  · intro heq
    exact hData.2.2.1 (Subtype.ext heq)
  · dsimp [l]; omega
  · dsimp [m,l]; omega
  · simp [M,P,hM]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
