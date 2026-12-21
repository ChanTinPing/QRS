module

public import TrueFourCycleIndependentOffInjectiveNativeAtomBridge
public import TrueFourCycleIndependentOffActualRosterEndpoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Canonical actual child cell: zero deficit and a nonnested
typed pair imply the exact atom assumptions of the retained
relative bound, with no extra clock or sparsity hypothesis. -/
theorem off_native_canonical_injective_raw_atom
    (N d l r k : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject) (hz : z∈degreeGateNativeMarkedSector N d l r k G) :
    let T := liveProposals (physicalCompleteOffers N) G
    let J := offNativeSelectedMarkLift N d l r k G base z hz
    let S := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
    let L := degreeGateAncestralBirths S hs (degreeGateBirthParent J.t) (S.live J.t J.ht).1
    let R := degreeGateAncestralBirths S hs (degreeGateBirthParent J.u) (S.live J.u J.hu).1
    let U := degreeGateEdgeVertices (degreeGatePositiveSupport (L.toFinset∪R.toFinset))
    U.card-(U.image S.φ).card=0 →
    offNativeNested S hs J.t J.u J.ht J.hu=false →
    OffNativeRawAtomClean T d z := by
  intro T J S hs L R U hZero hFork
  have hCard : (U.image S.φ).card=U.card := by
    have hle : (U.image S.φ).card≤U.card := Finset.card_image_le
    omega
  have hInj : Set.InjOn S.φ ↑U := Finset.card_image_iff.mp hCard
  have hφ0 : S.φ 0=z.1.1 := (degree_gate_layers_extends
    (degreeGateCoverStart z.1.1 z.1.2 base) T (Nat.zero_le d)).φ_eq 0 (show (0:ℕ)<2 by decide)
  have hφ1 : S.φ 1=z.1.2 := (degree_gate_layers_extends
    (degreeGateCoverStart z.1.1 z.1.2 base) T (Nat.zero_le d)).φ_eq 1 (show (1:ℕ)<2 by decide)
  have hE : z.1∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G) := by
    obtain ⟨e,he,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hz
    exact he
  have hOrd := (physicalCompleteGraph_labels N (List.mem_toFinset.mp
    (Finset.mem_filter.mp hE).1)).1.le
  have hRoot : degreeGateOrderedState (S.φ 0,S.φ 1)=z.1 := by
    rw [hφ0,hφ1]
    exact Prod.ext (min_eq_left hOrd) (max_eq_right hOrd)
  have hSame : S.physical J.t=S.physical J.u :=
    (congrArg Prod.snd J.addrLeft).trans (congrArg Prod.snd J.addrRight).symm
  let E := degreeGateNativeAtlas z.1.1 z.1.2 base T d
  have hLift (o : DegreeGateWordOffer) (ho : o∈degreeGateDirectRoster T d z.1 none) :
      ∃ (w : Offer) (hw : w∈S.roster), degreeGateOfferAddress S hs w hw=o := by
    have he : canonicalEdge z.1.1 z.1.2=z.1 :=
      Prod.ext (min_eq_left hOrd) (max_eq_right hOrd)
    let x := E.symm ⟨o,he.symm ▸ ho⟩
    have hx : (E x).val=o := congrArg Subtype.val (E.apply_symm_apply ⟨o,he.symm ▸ ho⟩)
    change degreeGateCandidateCode S hs x.val=o at hx
    exact ⟨x.val,x.property,by simpa [degreeGateCandidateCode,x.property] using hx⟩
  have hChart := off_native_injective_chart_raw_atom S hs
    (degree_gate_triangles_layers T _ (degree_gate_triangles_start _ _ _) d)
    T (degree_gate_layers_typed (degreeGateCoverStart z.1.1 z.1.2 base) T
      (by simp [degreeGateTyped,degreeGateCoverStart]) d) d J.t J.u J.ht J.hu J.distinct hSame
  dsimp only at hChart
  rw [hRoot,J.addrLeft,J.addrRight] at hChart
  have hEntries : (z.2.1.1,z.2.2)∈degreeGateDirectRoster T d z.1 none ∧
      (z.2.1.2,z.2.2)∈degreeGateDirectRoster T d z.1 none := by
    obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨⟨m,n⟩,hm,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hR,_,hT,_,_,_⟩ := Finset.mem_filter.mp hm
    obtain ⟨hM,hN⟩ := Finset.mem_product.mp hR
    exact ⟨hM,hT.symm ▸ hN⟩
  simpa only [Prod.eta] using hChart hInj hLift hFork hEntries.1 hEntries.2

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
