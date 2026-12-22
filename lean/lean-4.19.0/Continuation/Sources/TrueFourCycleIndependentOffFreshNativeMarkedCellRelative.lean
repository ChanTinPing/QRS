module

public import TrueFourCycleIndependentOffFreshNativeAtlasGeometry
public import TrueFourCycleIndependentOffFreshRelativeAtActualCut
public import BookPrivateCavitySameMStaticTrueDegreeGateHostNativeCoefficient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set Filter JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Geometric membership for a literal native marked object. It
exhibits its two formally distinct own cover positions; nothing
identifies clock occurrences by equal physical labels. -/
def OffFreshNativeObjectGeometry (T : Finset Offer) (z : DegreeGateHostMarkedObject) : Prop :=
  ∃ (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S),
    degreeGateTyped S T ∧
    ∃ (u v : Offer) (hu : u∈S.roster) (hv : v∈S.roster),
      u≠v ∧ degreeGateOrderedState (S.φ 0,S.φ 1)=z.1 ∧
      degreeGateOfferAddress S hs u hu=(z.2.1.1,z.2.2) ∧
      degreeGateOfferAddress S hs v hv=(z.2.1.2,z.2.2) ∧
      OffFreshAtlasGeometry S hs u v hu hv

def offFreshNativeMarkedSector (N d l r k : ℕ) (G : Graph) :
    Finset DegreeGateHostMarkedObject :=
  (degreeGateNativeMarkedSector N d l r k G).filter
    (OffFreshNativeObjectGeometry (liveProposals (physicalCompleteOffers N) G))

/-- Actual masked polynomial coefficient on one fresh native marked
cell, at the chart's own l/r/k indices. All formal geometry
conditions now concern a single literal atlas witness. -/
theorem off_fresh_native_marked_cell_relative
    (N d q l r k : ℕ) (G : Graph) (a : ℝ≥0∞) [Fact (a≤1)]
    (h δ ρ : ℝ) (hh : 0<h) (hδ₀ : 0≤δ) (hδ₁ : δ≤1/2) (hρ : 0≤ρ)
    (hDL : q+l+1≤d) (hDR : q+r+1≤d) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ b∈T,Eligible G b := fun _ hb=>(mem_filter.mp hb).2
    let K := degreeGateEdgeCatalog T
    let C := physicalCatalog G T hw
    let η := Real.exp (2*((1+2*(l+(r-k)):ℕ):ℝ)*δ)-1+2*ρ
    (∀ (τ : CutFace T) (j : ℕ),j≥q→∀ (e : CutEdge G) (Z : Finset Offer),
      Z.card≤3→∀ s∈Icc (0:ℝ) 1,
      |(∏ b∈(K.offers e.1)\Z,
        (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 b s).toReal))-
        degreeGateModelQ h s|≤δ*degreeGateModelQ h s) →
    (∀ (τ : CutFace T) (j : ℕ),j≥q→∀ (e : CutEdge G) (b : CutFace T),b∈C.offers e→
      ∀ s∈Icc (0:ℝ) 1,
        (K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 b.1 s).toReal≤ρ) →
    η≤1 →
    ∀ z∈offFreshNativeMarkedSector N d l r k G,
      let W := degreeGateModelQ h 1 * degreeGateForkMass h (l-k) (r-k) k 1
      |degreeGateNativeMarkedCoefficient N d G 1 a.toReal z -
        (-1:ℝ)^(l+(r-k))*W|≤η*W := by
  intro T hw K C η hRow hHit hη z hz
  obtain ⟨hz,hGeom⟩ := mem_filter.mp hz
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hz
  obtain ⟨_,heG⟩ := mem_filter.mp he
  obtain ⟨⟨m,n⟩,hM,rfl⟩ := mem_image.mp hx
  obtain ⟨hR,hNe,hType,hl',hr',hCut⟩ := mem_filter.mp hM
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hR
  have ht : m.2∈T := (degree_gate_direct_roster_spec T d e none m.1 m.2).mp hm |>.2.2.1
  let τ : CutFace T := ⟨m.2,ht⟩
  have hM' : (m.1,m.2)=m := Prod.eta _
  have hN' : (n.1,m.2)=n := Prod.ext rfl hType
  obtain ⟨S,hs,hTyped,u,v,hu,hv,hUV,hRoot,hU,hV,hGeo⟩ := hGeom
  change degreeGateOfferAddress S hs u hu=(m.1,m.2) at hU
  change degreeGateOfferAddress S hs v hv=(n.1,m.2) at hV
  rw [hM'] at hU
  rw [hN'] at hV
  have hType' : S.physical u=S.physical v :=
    (congrArg Prod.snd hU).trans (hType.trans (congrArg Prod.snd hV).symm)
  have hA := off_fresh_atlas_atom_inputs S hs T hTyped d u v hu hv hUV hType' hGeo
  dsimp only at hA
  rw [hRoot,hU,hV] at hA
  obtain ⟨hmn,hnm,hP,hO⟩ := hA hm hn
  have hPhys : S.physical u=τ.1 := congrArg Prod.snd hU
  have hPD : q+m.1.length+1≤d := hl'.symm ▸ hDL
  have hQD : q+n.1.length+1≤d := hr'.symm ▸ hDR
  let I : ↥(degreeGateDirectRoster T d e none) := ⟨m,hm⟩
  let J : ↥(degreeGateDirectRoster T d e none) := ⟨n,hn⟩
  have hkM : k≤m.1.length := by
    by_contra hh
    exact (Nat.lt_irrefl _) ((hCut _).mpr (Nat.lt_of_not_ge hh)).choose
  have hkN : k≤n.1.length := by
    by_contra hh
    exact (Nat.lt_irrefl _) ((hCut _).mpr (Nat.lt_of_not_ge hh)).choose_spec.choose
  have hCard := degree_gate_actual_fork_exact_card T d e none m n hm hn k hkM hkN hCut
  have hVisit : (degreeGateVisitWords (degreeGateDirectRoster T d e none) e m n).card =
      1+2*(l+(r-k)) := by
    rw [degree_gate_visit_card_eq,hCard,hl',hr']
  have hη' : Real.exp (2*((degreeGateVisitWords
      (degreeGateDirectRoster T d e none) e m n).card:ℝ)*δ)-1+2*ρ=η := by
    rw [hVisit]
  have hBound := off_fresh_actual_signed_relative_coefficient_one G T hw τ a q d e heG none I J
    hmn hnm hPD hQD h δ ρ hh hδ₀ hδ₁ hρ (by simpa only [hPhys] using hP)
    (by simpa only [hPhys] using hO) (hRow τ) (hHit τ) (hη'.symm ▸ hη)
  let F := degreeGateMean (degreeGateDelta I (degreeGateDelta J (degreeGateDirectPay T d e none 1)))
      ((((univ.filter (fun z : ↥(degreeGateDirectRoster T d e none) => z.1.2=m.2)).erase I).erase J).toList)
        ∅ a.toReal
  have hPaid := off_fresh_signed_relative_at_actual_cut T d e none m n hm hn k hkM hkN hCut
    F h (Real.exp (2*((degreeGateVisitWords (degreeGateDirectRoster T d e none) e m n).card:ℝ)*δ)-1+2*ρ)
    hBound
  have hCoeff : degreeGateNativeMarkedCoefficient N d G 1 a.toReal (e,(m.1,n.1),m.2)=F := by
    unfold degreeGateNativeMarkedCoefficient
    dsimp only
    change (if h : (m.1,m.2)∈degreeGateDirectRoster T d e none then _ else _)=_
    rw [dite_eq_left (show (m.1,m.2)∈degreeGateDirectRoster T d e none from hm),hN',dite_eq_left hn]
  rw [hCoeff]
  rw [hη',hl',hr'] at hPaid
  have hK' : (l-k)+(r-k)+k=l+(r-k) := by
    have h : k≤l := hl' ▸ hkM
    omega
  simpa only [hK'] using hPaid

#print axioms off_fresh_native_marked_cell_relative
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
