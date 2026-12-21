module

public import TrueFourCycleLongInjectiveActualClockCellRate
public import TrueFourCycleLongInjectiveActualClockCountFold
public import TrueFourCycleLongInjectiveActualShapePrice
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal
noncomputable section

/-- One true accepted shape: place all injective labels on the
actual triangle roster, and sum the actual marked coefficient at
one common dial. Only deterministic relative count and the common
all-depth calibration are required. -/
theorem longInjective_actual_cell_from_common_clock_bounds
    (N d k B L J a b q : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (hOut : L<a∨L<b) (hd : q+J+1≤d) (hJ : 1≤J) (hTot : k+1+a+b≤J)
    (dial : ℝ≥0∞) [Fact (dial≤1)] (h Deg X δ ε : ℝ)
    (hh : 0<h) (hDeg : 0<Deg) (hX : 1≤X) (hδ : 0≤δ) (hε : 0≤ε)
    (hSmall : 20000*(J:ℝ)*X^3*δ≤1) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ b∈T,Eligible G b := fun _ hb=>(mem_filter.mp hb).2
    let K := degreeGateEdgeCatalog T
    let C := physicalCatalog G T hw
    (∀ (τ : CutFace T) (j : ℕ),j≥q→∀ (e : CutEdge G) (Z : Finset Offer),
      Z.card≤3→∀ s∈Icc (0:ℝ) 1,
        |(∏ t∈(K.offers e.1)\Z,
          (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 dial) j e.1 t s).toReal))-
          degreeGateModelQ h s|≤1200*X^3*δ*degreeGateModelQ h s) →
    (∀ (τ : CutFace T) (j : ℕ),j≥q→∀ (e : CutEdge G) (t : CutFace T),t∈C.offers e→
      ∀ s∈Icc (0:ℝ) 1,
        (K.gatedRegularHit (degreeGateFixedTypeClock τ.1 dial) j e.1 t.1 s).toReal≤9*X*δ) →
    let A := longInjectiveActualAllTypeShape N d k B L J a b G base e hS
    let M := longInjectivePhaseCountPrediction h Deg k a b
    |(A.card:ℝ)-M|≤ε*M →
    let α := (6*h/Deg)*degreeGateModelQ h 1
    let P := longInjectiveSignedPhaseAtom (degreeGateNormHorizon h) k a b
    let η := 20000*(J:ℝ)*X^3*δ
    |(∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 dial.toReal z)-α*P|≤
      (η*(1+ε)+ε)*|α*P| := by
  intro T hw K C hRow hHit A M hGeom α P η
  let ζ := 1200*X^3*δ
  let ρ := 9*X*δ
  obtain ⟨hζ,hζ1,hρ,hη,hη1,hE⟩ := longInjective_actual_clock_cell_rate
    J k a b hJ hTot X δ hX hδ hSmall
  exact longInjective_actual_all_type_clock_count_fold N d k B L J a b G base e hS he
    h Deg η ε hh hDeg hη hε (degreeGateNativeMarkedCoefficient N d G 1 dial.toReal)
    (fun τ _=>longInjective_actual_ordered_calibration N d q k B L J a b G base τ e hS
      hOut he dial h ζ ρ η hh hζ hζ1 hρ (by omega) (by omega) hE hη1 hRow hHit) hGeom
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
