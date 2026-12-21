module

public import TrueFourCycleIndependentOffNativeMarkedCoefficient
public import TrueFourCycleIndependentOffNativeGateMultiplicity
public import BookPrivateCavitySameMStaticTrueDegreeGateHostNativeCoefficient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Every raw ordered native second-jet pair has its literal canonical
lift. This is the same atlas used in the archived physical subset
theorem, before discarding any repeated or nested paths. -/
theorem off_native_raw_ordered_lift
    (N d l r k : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject) (hz : z∈degreeGateNativeMarkedSector N d l r k G) :
    Nonempty (OffNativeOrderedMarkLift
      (liveProposals (physicalCompleteOffers N) G) d base z) := by
  obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp hz
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨he₀,_⟩ := Finset.mem_filter.mp he
  have hE := physicalCompleteGraph_labels N (List.mem_toFinset.mp he₀)
  obtain ⟨⟨m,n⟩,hM,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hR,hNe,_,_,_,_⟩ := Finset.mem_filter.mp hM
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hR
  let C := degreeGateLayers T (degreeGateCoverStart e.1 e.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start e.1 e.2 base) d
  have heO : canonicalEdge e.1 e.2=e :=
    Prod.ext (min_eq_left hE.1.le) (max_eq_right hE.1.le)
  let E := degreeGateNativeAtlas e.1 e.2 base T d
  let m' := E.symm ⟨m,heO.symm ▸ hm⟩
  let n' := E.symm ⟨n,heO.symm ▸ hn⟩
  have hm' : (E m').val=m := congrArg Subtype.val (E.apply_symm_apply ⟨m,heO.symm ▸ hm⟩)
  have hn' : (E n').val=n := congrArg Subtype.val (E.apply_symm_apply ⟨n,heO.symm ▸ hn⟩)
  have hmCode : degreeGateOfferAddress C hs m'.val m'.property=m := by
    change degreeGateCandidateCode C hs m'.val=m at hm'
    simpa [degreeGateCandidateCode,m'.property] using hm'
  have hnCode : degreeGateOfferAddress C hs n'.val n'.property=n := by
    change degreeGateCandidateCode C hs n'.val=n at hn'
    simpa [degreeGateCandidateCode,n'.property] using hn'
  have hDistinct : m'.val≠n'.val := by
    intro h
    apply hNe
    exact hm'.symm.trans ((congrArg (fun x=>degreeGateCandidateCode C hs x) h).trans hn')
  have hType : m.2=n.2 := (Finset.mem_filter.mp hM).2.2.1
  have hnCode' : degreeGateOfferAddress C hs n'.val n'.property=(n.1,m.2) := by
    rw [hnCode,hType]
  exact ⟨⟨m'.val,n'.val,m'.property,n'.property,hDistinct,hmCode,hnCode'⟩⟩

theorem off_native_original_lift_no_injective_disjoint
    {T : Finset Offer} {d : ℕ} {base : Offer} {z : DegreeGateHostMarkedObject}
    (J : OffNativeOrderedMarkLift T d base z) (tip k cutoff : ℕ) :
    J.sector tip k cutoff≠.injectiveDisjoint := by
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  have ht : C.physical J.t=z.2.2 := congrArg Prod.snd J.addrLeft
  have hu : C.physical J.u=z.2.2 := congrArg Prod.snd J.addrRight
  exact off_native_common_type_injective_disjoint_zero C hs J.t J.u J.ht J.hu
    (ht.trans hu.symm) tip k cutoff

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
