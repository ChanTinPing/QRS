module

public import TrueFourCycleIndependentOffShortStoppedThreeDebts
public import TrueFourCycleIndependentOffRawAtomCleanPrice
public import TrueFourCycleIndependentOffShortSoleAliasCommonTipClock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Same-host sole-alias coefficient sum. The complete original atlas
for each permitted tip is read before averaging, and the single
leading signed fork integral is independent of the actual tip. -/
theorem off_short_sole_alias_actual_geometry_tip_sum
    (N d q l r k : ℕ) (G : Graph) (a : ℝ≥0∞) [Fact (a≤1)]
    (h δ ρ : ℝ) (hh : 0<h) (hδ₀ : 0≤δ) (hδ₁ : δ≤1/2) (hρ : 0≤ρ)
    (hDL : q+l+1≤d) (hDR : q+r+1≤d)
    {I : Type*} (A : Finset I) (z : I→DegreeGateHostMarkedObject) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ b∈T,Eligible G b := fun _ hb=>(mem_filter.mp hb).2
    let K := degreeGateEdgeCatalog T
    let C := physicalCatalog G T hw
    let η := Real.exp (2*((1+2*(l+(r-k)):ℕ):ℝ)*δ)-1+2*ρ
    let M := degreeGateModelQ h 1 * degreeGateForkMass h (l-k) (r-k) k 1
    (∀ (τ : CutFace T) (j : ℕ), q ≤ j → ∀ (e : CutEdge G) (Z : Finset Offer),
      Z.card≤3→∀ s∈Set.Icc (0:ℝ) 1,
      |(∏ b∈(K.offers e.1)\Z,
        (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 b s).toReal))-
        degreeGateModelQ h s|≤δ*degreeGateModelQ h s) →
    (∀ (τ : CutFace T) (j : ℕ), q ≤ j → ∀ (e : CutEdge G) (b : CutFace T),b∈C.offers e→
      ∀ s∈Set.Icc (0:ℝ) 1,
        (K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 b.1 s).toReal≤ρ) →
    η≤1 →
    (∀ i∈A, z i∈degreeGateNativeMarkedSector N d l r k G) →
    (∀ i∈A,∃ (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
      (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster),
      degreeGateTyped S T ∧ t≠u ∧ S.physical t=S.physical u ∧
      OffFreshAtlasGeometry S hs t u ht hu ∧
      degreeGateOrderedState (S.φ 0,S.φ 1)=(z i).1 ∧
      degreeGateOfferAddress S hs t ht=((z i).2.1.1,(z i).2.2) ∧
      degreeGateOfferAddress S hs u hu=((z i).2.1.2,(z i).2.2)) →
    |(∑ i∈A,degreeGateNativeMarkedCoefficient N d G 1 a.toReal (z i))-
      (A.card:ℝ)*((-1:ℝ)^(l+(r-k))*M)|≤(A.card:ℝ)*(η*M) := by
  intro T hw K C η M hRow hHit hη hSect hGeo
  apply off_short_sole_alias_sum_relative_tips
  intro i hi
  obtain ⟨S,hs,t,u,ht,hu,hT,hNe,hSame,hFresh,hRoot,hL,hR⟩ := hGeo i hi
  have hMem := hSect i hi
  obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp hMem
  obtain ⟨⟨m,n⟩,hMN,hz⟩ := Finset.mem_image.mp hx
  obtain ⟨hPair,_,hType,_,_,_⟩ := Finset.mem_filter.mp hMN
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hPair
  have h₀ : e=(z i).1 := congrArg Prod.fst hz
  have h₁ : (m.1,m.2)=((z i).2.1.1,(z i).2.2) :=
    Prod.ext (congrArg (fun x : DegreeGateHostMarkedObject=>x.2.1.1) hz)
      (congrArg (fun x : DegreeGateHostMarkedObject=>x.2.2) hz)
  have h₂ : (n.1,n.2)=((z i).2.1.2,(z i).2.2) :=
    Prod.ext (congrArg (fun x : DegreeGateHostMarkedObject=>x.2.1.2) hz)
      (hType.symm.trans (congrArg (fun x : DegreeGateHostMarkedObject=>x.2.2) hz))
  have hm' : degreeGateOfferAddress S hs t ht∈degreeGateDirectRoster T d
      (degreeGateOrderedState (S.φ 0,S.φ 1)) none := by simpa only [hRoot,hL,←h₀,←h₁] using hm
  have hn' : degreeGateOfferAddress S hs u hu∈degreeGateDirectRoster T d
      (degreeGateOrderedState (S.φ 0,S.φ 1)) none := by simpa only [hRoot,hR,←h₀,←h₂] using hn
  have hAtoms := off_fresh_atlas_atom_inputs S hs T hT d t u ht hu hNe hSame hFresh hm' hn'
  have hp : S.physical t=(z i).2.2 := congrArg Prod.snd hL
  have hClean : OffNativeRawAtomClean T d (z i) := by
    simpa only [OffNativeRawAtomClean,hRoot,hL,hR,hp] using hAtoms
  exact off_native_atom_clean_cell_relative N d q l r k G a h δ ρ hh hδ₀ hδ₁ hρ hDL hDR
    hRow hHit hη (z i) (hSect i hi) hClean

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
