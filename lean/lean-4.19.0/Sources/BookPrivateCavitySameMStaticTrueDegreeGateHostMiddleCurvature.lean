module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostWindowCurvature
public import BookPrivateCavitySameMStaticTrueDegreeGateHostLongCoeff
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def DegreeGateMiddleMark (N d q J : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject) : Prop :=
  J < degreeGateNativePositiveCount N d G z ∧
  q+z.2.1.1.length+1≤d ∧ q+z.2.1.2.length+1≤d

def degreeGatePhysicalMiddleMarkObjects (N d q J : ℕ) (G : Graph) (e : Edge) (t : Offer) :
    Finset DegreeGateHostMarkedObject :=
  ((degreeGatePhysicalRootMarks N d G e t).map (fun z => (e,(z.1.1.1,z.2.1.1.1),t))).toFinset.filter
    (DegreeGateMiddleMark N d q J G)

def degreeGateNativeCurvMiddle (N d q J : ℕ) (G : Graph) (e : Edge) (t : Offer) (s a : ℝ) : ℝ :=
  2*∑ z∈degreeGatePhysicalMiddleMarkObjects N d q J G e t,degreeGateNativeMarkedCoefficient N d G s a z

theorem degree_gate_middle_mark_object_sector (N d q J : ℕ) (G : Graph) (e : Edge) (t : Offer)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (z : DegreeGateHostMarkedObject) (hz : z∈degreeGatePhysicalMiddleMarkObjects N d q J G e t) :
    ∃ m∈(range (2*d+1)).filter (fun m=>J<m),∃ k∈range (m+1),∃ l∈range (m-k+1),
      q+(k+l)+1≤d ∧ q+(m-l)+1≤d ∧ z∈degreeGateNativeMarkedSector N d (k+l) (m-l) k G := by
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨hZ,hDepth⟩ := mem_filter.mp hz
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
  obtain ⟨hLarge,hL,hR⟩ := hDepth
  change J<degreeGateNativePositiveCount N d G (e,(M.1,P.1),t) at hLarge
  change q+M.1.length+1≤d at hL
  change q+P.1.length+1≤d at hR
  unfold degreeGateNativePositiveCount at hLarge
  change J<(degreeGatePositiveSelected (degreeGateDirectRoster T d e none) (M.1,t) (P.1,t)).card at hLarge
  have hM' : (M.1,t)=M := Prod.ext rfl hM.symm
  have hP' : (P.1,t)=P := Prod.ext rfl hP.symm
  rw [hM',hP',hCard] at hLarge
  let m := M.1.length+(P.1.length-k)
  let l := M.1.length-k
  have hm : m∈(range (2*d+1)).filter (fun m=>J<m) :=
    mem_filter.mpr ⟨mem_range.mpr (by dsimp [m]; omega),hLarge⟩
  have hk : k∈range (m+1) := mem_range.mpr (by dsimp [m]; omega)
  have hl : l∈range (m-k+1) := mem_range.mpr (by dsimp [m,l]; omega)
  refine ⟨m,hm,k,hk,l,hl,by dsimp [m,l]; omega,by dsimp [m,l]; omega,mem_biUnion.mpr ⟨e,he,?_⟩⟩
  apply mem_image.mpr
  refine ⟨(M,P),mem_filter.mpr ⟨Finset.mem_product.mpr ⟨x.1.2,x.2.1.2⟩,?_,hEq,?_,?_,hCut⟩,?_⟩
  · intro heq
    exact hData.2.2.1 (Subtype.ext heq)
  · dsimp [l]; omega
  · dsimp [m,l]; omega
  · simp [M,P,hM]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
