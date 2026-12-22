module

public import TrueFourCycleLongInjectiveMiddleCoefficient
public import TrueFourCycleIndependentOffRawAtomCleanPrice
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Lift the one-sided raw-cone bound through the actual native
physical coefficient and the exact shared index. The large-length
middle cell need not be a small relative perturbation. -/
theorem longInjective_native_middle_atom_upper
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
    ∀ z∈degreeGateNativeMarkedSector N d l r k G, OffNativeRawAtomClean T d z →
      let W := degreeGateModelQ h 1 * degreeGateForkMass h (l-k) (r-k) k 1
      |degreeGateNativeMarkedCoefficient N d G 1 a.toReal z|≤(1+η)*W := by
  intro T hw K C η hRow hHit z hz hGeom
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hz
  obtain ⟨_,heG⟩ := mem_filter.mp he
  obtain ⟨⟨m,n⟩,hM,rfl⟩ := mem_image.mp hx
  obtain ⟨hR,hNe,hType,hl',hr',hCut⟩ := mem_filter.mp hM
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hR
  have ht : m.2∈T := (degree_gate_direct_roster_spec T d e none m.1 m.2).mp hm |>.2.2.1
  let τ : CutFace T := ⟨m.2,ht⟩
  have hN' : (n.1,m.2)=n := Prod.ext rfl hType
  have hAtom : OffNativeRawAtomClean T d (e,(m.1,n.1),m.2) := hGeom
  unfold OffNativeRawAtomClean at hAtom
  dsimp only at hAtom
  rw [hN'] at hAtom
  obtain ⟨hmn,hnm,hP,hO⟩ := hAtom
  have hMP : m.2=τ.1 := rfl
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
  have hBound := longInjective_actual_middle_coefficient_upper G T hw τ a q d e heG none I J
    hmn hnm hPD hQD h δ ρ hh hδ₀ hδ₁ hρ (by simpa only [hMP] using hP)
    (by simpa only [hMP] using hO) (hRow τ) (hHit τ)
  let F := degreeGateMean (degreeGateDelta I (degreeGateDelta J (degreeGateDirectPay T d e none 1)))
      ((((univ.filter (fun z : ↥(degreeGateDirectRoster T d e none) => z.1.2=m.2)).erase I).erase J).toList)
        ∅ a.toReal
  have hCoeff : degreeGateNativeMarkedCoefficient N d G 1 a.toReal (e,(m.1,n.1),m.2)=F := by
    unfold degreeGateNativeMarkedCoefficient
    dsimp only
    change (if h : (m.1,m.2)∈degreeGateDirectRoster T d e none then _ else _)=_
    rw [dite_eq_left (show (m.1,m.2)∈degreeGateDirectRoster T d e none from hm),hN',dite_eq_left hn]
  obtain ⟨k',hk'L,hk'R,hK',hPaid⟩ := hBound
  have hCount : (degreeGatePositiveSelected (degreeGateDirectRoster T d e none) m n).card =
      (m.1.length-k)+(n.1.length-k)+k := by rw [hCard]; omega
  change k'≤m.1.length at hk'L
  change k'≤n.1.length at hk'R
  change (degreeGatePositiveSelected (degreeGateDirectRoster T d e none) m n).card =
    (m.1.length-k')+(n.1.length-k')+k' at hK'
  have hSame : k'=k := by omega
  rw [hCoeff]
  rw [hSame,hη',hl',hr'] at hPaid
  exact hPaid

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
