module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostNativeSector
public import BookPrivateCavitySameMStaticTrueDegreeGateHostExactForkCard
public import BookPrivateCavitySameMStaticTrueDegreeGateDirectCoefficientBound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def degreeGateNativeMarkedCoefficient (N d : ℕ) (G : Graph) (s a : ℝ)
    (z : DegreeGateHostMarkedObject) : ℝ :=
  let T := liveProposals (physicalCompleteOffers N) G
  let e := z.1
  let τ := z.2.2
  let m : DegreeGateWordOffer := (z.2.1.1,τ)
  let n : DegreeGateWordOffer := (z.2.1.2,τ)
  let U := degreeGateDirectRoster T d e none
  if hM : m∈U then
    if hN : n∈U then
      let I : ↥U := ⟨m,hM⟩
      let J : ↥U := ⟨n,hN⟩
      let R := ((univ.filter (fun q : ↥U => q.1.2=τ)).erase I).erase J
      degreeGateMean (degreeGateDelta I (degreeGateDelta J (degreeGateDirectPay T d e none s)))
        R.toList ∅ a
    else 0
  else 0

def DegreeGatePhysicalRowCal (N q : ℕ) (G : Graph) (a : ℝ≥0∞) (h H : ℝ) : Prop :=
  let T := liveProposals (physicalCompleteOffers N) G
  ∀ τ∈T, ∀ j≥q,∀ (r : CutEdge G) (Z : Finset Offer), Z.card≤3→∀ t∈Set.Icc (0:ℝ) 1,
    (∏ b∈((degreeGateEdgeCatalog T).offers r.1)\Z,
      (1-(degreeGateEdgeCatalog T).gatedBranchLaw (degreeGateFixedTypeClock τ a) j r.1 b
        ((degreeGateEdgeCatalog T).gatedHit j r.1 b t)).toReal) ≤ H*degreeGateModelQ h t

theorem degree_gate_native_sector_coefficient_bound
    (N d q l r k : ℕ) (G : Graph) (s h H : ℝ) (a : ℝ≥0∞) [Fact (a≤1)]
    (hs : s∈Set.Icc 0 1) (hh : 0<h) (hH : 0≤H) (hl : q+l+1≤d) (hr : q+r+1≤d)
    (hCal : DegreeGatePhysicalRowCal N q G a h H)
    (z : DegreeGateHostMarkedObject) (hz : z∈degreeGateNativeMarkedSector N d l r k G) :
    |degreeGateNativeMarkedCoefficient N d G s a.toReal z| ≤
      2*(H^(1+2*(l+(r-k)))*degreeGateModelQ h s*degreeGateForkMass h (l-k) (r-k) k 1) := by
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hz
  obtain ⟨_,heG⟩ := mem_filter.mp he
  obtain ⟨⟨m,n⟩,hM,rfl⟩ := mem_image.mp hx
  obtain ⟨hR,_,hType,hl',hr',hCut⟩ := mem_filter.mp hM
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hR
  have ht : m.2 ∈ T := (degree_gate_direct_roster_spec T d e none m.1 m.2).mp hm |>.2.2.1
  let I : ↥(degreeGateDirectRoster T d e none) := ⟨m,hm⟩
  let J : ↥(degreeGateDirectRoster T d e none) := ⟨n,hn⟩
  have hCal' := hCal m.2 ht
  obtain ⟨k',hkM,hkN,hC,hEst⟩ := degree_gate_actual_direct_coefficient_bound G T
    (fun t ht => (mem_filter.mp ht).2) e heG none m.2 a d q I J
    (hl'.symm ▸ hl) (hr'.symm ▸ hr) s h H hs hh hH hCal'
  have hkM' : k≤m.1.length := by
    by_cases hn : k≤m.1.length
    · exact hn
    · exact False.elim ((Nat.lt_irrefl _) ((hCut _).mpr (Nat.lt_of_not_ge hn)).choose)
  have hkN' : k≤n.1.length := by
    by_cases hn : k≤n.1.length
    · exact hn
    · exact False.elim ((Nat.lt_irrefl _) ((hCut _).mpr (Nat.lt_of_not_ge hn)).choose_spec.choose)
  have hP := degree_gate_actual_fork_exact_card T d e none m n hm hn k hkM' hkN' hCut
  change (degreeGatePositiveSelected (degreeGateDirectRoster T d e none) m n).card =
    (m.1.length-k')+(n.1.length-k')+k' at hC
  change k'≤m.1.length at hkM
  change k'≤n.1.length at hkN
  have hK : k'=k := by omega
  subst k'
  have hEq : (n.1,m.2)=n := Prod.ext rfl hType
  have hCoeff : degreeGateNativeMarkedCoefficient N d G s a.toReal (e,(m.1,n.1),m.2) =
      degreeGateMean (degreeGateDelta I (degreeGateDelta J (degreeGateDirectPay T d e none s)))
        (((univ.filter (fun z : ↥(degreeGateDirectRoster T d e none) => z.1.2=m.2)).erase I).erase J).toList
        ∅ a.toReal := by
    unfold degreeGateNativeMarkedCoefficient
    dsimp only
    change (if h : (m.1,m.2)∈degreeGateDirectRoster T d e none then _ else _) = _
    rw [dite_eq_left (show (m.1,m.2)∈degreeGateDirectRoster T d e none from hm), hEq, dite_eq_left hn]
  rw [hCoeff]
  simpa only [I,J,hP,hl',hr'] using hEst

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
