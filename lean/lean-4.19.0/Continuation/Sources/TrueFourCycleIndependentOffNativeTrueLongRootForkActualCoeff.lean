module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkActualRelative
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Literal zero-trunk marked coefficient. The atom-clean premise
is discharged by the true source selector, not assumed alongside
the actual all-dial relative row calibration. -/
theorem off_native_true_long_root_actual_coefficient_price
    (N d q L l r : ℕ) (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N))
    (a : ℝ≥0∞) [Fact (a≤1)] (h δ ρ : ℝ)
    (hh : 0<h) (hδ₀ : 0≤δ) (hδ₁ : δ≤1/2) (hρ : 0≤ρ)
    (hDL : q+l+1≤d) (hDR : q+r+1≤d) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ b∈T,Eligible G b := fun _ hb=>(mem_filter.mp hb).2
    let K := degreeGateEdgeCatalog T
    let C := physicalCatalog G T hw
    let η := Real.exp (2*((1+2*(l+r):ℕ):ℝ)*δ)-1+2*ρ
    (∀ (τ : CutFace T), ∀ j ≥ q,∀ (e : CutEdge G) (Z : Finset Offer),
      Z.card≤3→∀ s∈Icc (0:ℝ) 1,
      |(∏ b∈(K.offers e.1)\Z,
        (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 b s).toReal))-
        degreeGateModelQ h s|≤δ*degreeGateModelQ h s) →
    (∀ (τ : CutFace T), ∀ j ≥ q,∀ (e : CutEdge G) (b : CutFace T),b∈C.offers e→
      ∀ s∈Icc (0:ℝ) 1,
        (K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 b.1 s).toReal≤ρ) →
    η≤1 →
    ∀ z∈offNativeTrueLongRootForkRoster N d L l r G base,
      let W := degreeGateModelQ h 1 * degreeGateForkMass h l r 0 1
      |degreeGateNativeMarkedCoefficient N d G 1 a.toReal z - (-1:ℝ)^(l+r)*W|≤η*W := by
  intro T hw K C η hRow hHit hη z hz
  have hR : z∈degreeGateNativeMarkedSector N d l r 0 G := by
    unfold offNativeTrueLongRootForkRoster at hz
    split at hz
    · exact off_short_true_root_fork_roster_native N d (max l r) l r G base hz
    · simp at hz
  simpa only [Nat.sub_zero] using off_native_atom_clean_cell_relative N d q l r 0 G a h δ ρ hh hδ₀ hδ₁ hρ hDL hDR
    hRow hHit (by simpa only [Nat.sub_zero] using hη) z hR
    (off_native_true_long_root_actual_atom_clean N d L l r G base hG z hz)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
