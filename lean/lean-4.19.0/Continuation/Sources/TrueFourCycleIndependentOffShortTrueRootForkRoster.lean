module

public import TrueFourCycleIndependentOffShortTrueRootForkActualCal
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Choose from the *zero* shared native roster, not from the k=0
positive-trunk fibre. Keep the same raw labels and the formal
paint test on the full two positive paths. -/
def offShortTrueRootForkRoster
    (N d L a b : ℕ) (G : Graph) (base : Offer) : Finset DegreeGateHostMarkedObject :=
  let T := liveProposals (physicalCompleteOffers N) G
  let A := degreeGateNativeMarkedSector N d a b 0 G
  (A.attach.filter fun z =>
    let C := degreeGateLayers T (degreeGateCoverStart z.val.1.1 z.val.1.2 base) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.val.1.1 z.val.1.2 base) d
    let K := offNativeSelectedMarkLift N d a b 0 G base z.val z.property
    let U := offShortFormalPairSupport C hs K.t K.u K.ht K.hu
    a≤L ∧ b≤L ∧ offShortTrueNonnested z.val.2.2 z.val.2.1.1 z.val.2.1.2 ∧
      Set.InjOn C.φ (↑U : Set ℕ)).map ⟨Subtype.val,Subtype.val_injective⟩

theorem off_short_true_root_fork_roster_native
    (N d L a b : ℕ) (G : Graph) (base : Offer) :
    offShortTrueRootForkRoster N d L a b G base⊆degreeGateNativeMarkedSector N d a b 0 G := by
  intro z hz
  obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hz
  exact w.property

theorem off_short_true_root_fork_roster_literal
    (N d L a b : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (hz : z∈offShortTrueRootForkRoster N d L a b G base) :
    let T := liveProposals (physicalCompleteOffers N) G
    z.1∈G.toFinset ∧ z.2.2∈T ∧ z.2.1.1.length=a ∧ z.2.1.2.length=b ∧
      z.2.1.1≠z.2.1.2 ∧
      (z.2.1.1,z.2.2)∈degreeGateDirectRoster T d z.1 none ∧
      (z.2.1.2,z.2.2)∈degreeGateDirectRoster T d z.1 none ∧
      (∀ j,¬DegreeGateSharedIndex z.2.1.1 z.2.1.2 j) := by
  intro T
  have hNative := off_short_true_root_fork_roster_native N d L a b G base hz
  obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp hNative
  obtain ⟨⟨m,n⟩,hM,hZ⟩ := Finset.mem_image.mp hX
  obtain ⟨hPair,hNe,hType,hL,hR,hK⟩ := Finset.mem_filter.mp hM
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hPair
  subst z
  have hT := (degree_gate_direct_roster_spec T d e none m.1 m.2).mp hm |>.2.2.1
  refine ⟨List.mem_toFinset.mpr (Finset.mem_filter.mp he).2,hT,hL,hR,?_,hm,?_,?_⟩
  · intro h
    exact hNe (Prod.ext h hType)
  · exact (Prod.ext rfl hType : (n.1,m.2)=n).symm ▸ hn
  · intro j hj
    exact Nat.not_lt_zero _ ((hK j).mp hj)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
