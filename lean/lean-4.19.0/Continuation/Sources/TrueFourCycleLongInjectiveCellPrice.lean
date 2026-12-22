module

public import TrueFourCycleLongInjectiveOrderedRectangle
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal
noncomputable section

/-- Literal original finite ordered coefficients after imposing the
long predicate. Calibration applies at width J; L is only the disjoint
short/long separator, not a bound on each long arm. -/
theorem longInjective_actual_ordered_calibration
    (N d q k B L J a b : ℕ) (G : Graph) (base τ₀ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hout : L<a ∨ L<b)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (dial : ℝ≥0∞) [Fact (dial≤1)] (h δ ρ η : ℝ)
    (hh : 0<h) (hδ₀ : 0≤δ) (hδ₁ : δ≤1/2) (hρ : 0≤ρ)
    (hDL : q+(k+1+a)+1≤d) (hDR : q+(k+1+b)+1≤d)
    (hη : Real.exp (2*((1+2*(k+1+a+b):ℕ):ℝ)*δ)-1+2*ρ≤η) (hη₁ : η≤1) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ b∈T,Eligible G b := fun _ hb=>(mem_filter.mp hb).2
    let K := degreeGateEdgeCatalog T
    let C := physicalCatalog G T hw
    (∀ (τ : CutFace T) (j : ℕ),j≥q→∀ (e : CutEdge G) (Z : Finset Offer),
      Z.card≤3→∀ s∈Icc (0:ℝ) 1,
      |(∏ b∈(K.offers e.1)\Z,
        (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 dial) j e.1 b s).toReal))-
        degreeGateModelQ h s|≤δ*degreeGateModelQ h s) →
    (∀ (τ : CutFace T) (j : ℕ),j≥q→∀ (e : CutEdge G) (b : CutFace T),b∈C.offers e→
      ∀ s∈Icc (0:ℝ) 1,
        (K.gatedRegularHit (degreeGateFixedTypeClock τ.1 dial) j e.1 b.1 s).toReal≤ρ) →
    let A := longInjectiveOrderedCell N d k B L J a b G base τ₀ e hSort
    |(∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 dial.toReal z)-
      (∑ z∈A,offShortActualNativeLeadingWeight h k z)|≤
        (A.card:ℝ)*(η*(degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1)) := by
  intro T hw K C hRow hHit A
  have hA : A=offShortActualOrderedLengthCell N d k B J J a b G base τ₀ e hSort := by
    simp [A,longInjectiveOrderedCell,hout]
  rw [hA]
  exact off_short_actual_ordered_cell_calibration N d q k B J J a b G base τ₀ e
    hSort he dial h δ ρ η hh hδ₀ hδ₁ hρ hDL hDR hη hη₁ hRow hHit

/-- The homogeneous signed coefficient of one of the true ordered
placements is independent of its physical labels. -/
theorem longInjective_actual_ordered_leading_constant
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (h : ℝ)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈longInjectiveOrderedCell N d k B L J a b G base τ e hSort) :
    offShortActualNativeLeadingWeight h k z =
      (-1:ℝ)^(k+1+a+b)*degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1 := by
  by_cases hout : L<a ∨ L<b
  · rw [longInjectiveOrderedCell,ite_eq_left hout] at hz
    obtain ⟨_,hL,hR⟩ := Finset.mem_filter.mp hz
    unfold offShortActualNativeLeadingWeight
    rw [hL,hR,show k+1+a-(k+1)=a by omega,show k+1+b-(k+1)=b by omega]
  · simp [longInjectiveOrderedCell,hout] at hz

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
