module

public import TrueFourCycleIndependentOffFreshNativeChartAtomClean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Finite relative fresh-tip payment with chart geometry substituted
for both atom conditions. The caller may get hRow/hHit with the
single depth in joint_uniform_physical_calibration. -/
theorem off_fresh_native_chart_signed_relative_one
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (a : ℝ≥0∞) [Fact (a≤1)] (N d : ℕ)
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S) (hTyped : degreeGateTyped S T)
    (U : Set ℕ) (x b c z : ℕ)
    (hx : x∈U) (hb : x≠b) (hc : x≠c) (hFresh : z∉S.φ '' U)
    (hRep : OffFreshSolePair S.φ U b c) (hZero : 0∈U) (hOne : 1∈U)
    (hFace : τ.1.edges.toFinset={canonicalEdge (S.φ x) (S.φ b),
      canonicalEdge (S.φ x) z,canonicalEdge (S.φ b) z})
    (p q : Edge) (hp : p∈S.graph) (hq : q∈S.graph)
    (hPL : p=canonicalEdge x b) (hQR : q=canonicalEdge x c)
    (hP : ∀ t∈degreeGateAncestralBirths S hs p hp,t.a∈U ∧ t.b∈U ∧ t.c∈U)
    (hQ : ∀ t∈degreeGateAncestralBirths S hs q hq,t.a∈U ∧ t.b∈U ∧ t.c∈U)
    (h δ ρ : ℝ) (hh : 0<h) (hδ₀ : 0≤δ) (hδ₁ : δ≤1/2) (hρ : 0≤ρ)
    (hRow : ∀ j≥N,∀ (r : CutEdge g) (Z : Finset Offer),Z.card≤3→∀ t∈Icc (0:ℝ) 1,
      let K := degreeGateEdgeCatalog T
      |(∏ q∈(K.offers r.1)\Z,
        (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j r.1 q t).toReal))-
        degreeGateModelQ h t|≤δ*degreeGateModelQ h t)
    (hHit : ∀ j≥N,∀ (r : CutEdge g) (t : CutFace T),t∈(physicalCatalog g T hT).offers r→
      ∀ s∈Icc (0:ℝ) 1,
        ((degreeGateEdgeCatalog T).gatedRegularHit (degreeGateFixedTypeClock τ.1 a)
          j r.1 t.1 s).toReal≤ρ) :
    let e := degreeGateOrderedState (S.φ 0,S.φ 1)
    let m : DegreeGateWordOffer := (degreeGateResourceAddress S hs p hp,τ.1)
    let n : DegreeGateWordOffer := (degreeGateResourceAddress S hs q hq,τ.1)
    let G := degreeGateDirectRoster T d e none
    e∈g →
    ∀ (hm : m∈G) (hn : n∈G),
    ¬DegreeGateClockCone m n → ¬DegreeGateClockCone n m →
    N+m.1.length+1≤d → N+n.1.length+1≤d →
    let P := degreeGatePositiveSelected G m n
    let V := degreeGateVisitWords G e m n
    let zm : ↥G := ⟨m,hm⟩
    let zn : ↥G := ⟨n,hn⟩
    let Z := (Finset.univ.filter fun w : ↥G=>w.1.2=τ.1).erase zm |>.erase zn
    let η := Real.exp (2*(V.card:ℝ)*δ)-1+2*ρ
    let σ := (-1:ℝ)^(offFreshNativeSignedExponent d m n)
    η≤1 →
    ∃ k,k≤m.1.length ∧ k≤n.1.length ∧ P.card=(m.1.length-k)+(n.1.length-k)+k ∧
      let H := degreeGateModelQ h 1 * degreeGateForkMass h (m.1.length-k) (n.1.length-k) k 1
      |degreeGateMean (degreeGateDelta zm (degreeGateDelta zn (degreeGateDirectPay T d e none 1)))
          Z.toList ∅ a.toReal - σ*H| ≤ η*H := by
  intro e m n G he hm hn hmn hnm hDM hDN P V zm zn Z η σ hη
  obtain ⟨hTypesP,hTypesO⟩ := off_fresh_native_chart_atom_clean S hs T hTyped d τ.1 U x b c z
    hx hb hc hFresh hRep hZero hOne hFace p q hp hq hPL hQR hP hQ
  exact off_fresh_actual_signed_relative_coefficient_one g T hT τ a N d e he none zm zn
    hmn hnm hDM hDN h δ ρ hh hδ₀ hδ₁ hρ hTypesP hTypesO hRow hHit hη

#print axioms off_fresh_native_chart_signed_relative_one
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
