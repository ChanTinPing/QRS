module

public import TrueFourCycleIndependentOffFreshCanonicalNativeSector
public import TrueFourCycleIndependentOffFreshNativeSectorSignedSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set Filter JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Direct pricing of the canonical native subfamily. Geometry
works on the one planted cover; the price remains the same
literal original marked coefficient. -/
theorem off_fresh_canonical_cell_homogeneous_relative
    (N d q l r k : ℕ) (G : Graph) (base : Offer) (a : ℝ≥0∞) [Fact (a≤1)]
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
    ∀ z∈offFreshCanonicalNativeSector N d l r k G base,
      |degreeGateNativeMarkedCoefficient N d G 1 a.toReal z - offFreshSectorHomogeneous h l r k|≤
        η*(degreeGateModelQ h 1*degreeGateForkMass h (l-k) (r-k) k 1) := by
  intro T hw K C η hRow hHit hη z hz
  have hz' := off_fresh_canonical_native_sector_sub N d l r k G base hz
  exact off_fresh_native_marked_cell_relative N d q l r k G a h δ ρ
    hh hδ₀ hδ₁ hρ hDL hDR hRow hHit hη z hz'

#print axioms off_fresh_canonical_cell_homogeneous_relative
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
