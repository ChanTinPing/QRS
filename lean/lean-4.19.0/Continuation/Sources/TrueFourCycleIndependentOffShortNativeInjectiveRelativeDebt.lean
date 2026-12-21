module

public import TrueFourCycleIndependentOffCanonicalInjectiveAtom
public import TrueFourCycleIndependentOffShortStoppedNumericDebts
public import TrueFourCycleIndependentOffShortSoleAliasCommonTipClock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline
open scoped Classical ENNReal BigOperators
noncomputable section

/-- First actual retained debt for a fixed native cell. Geometry of
the actual canonical selected lift supplies atom-clean; no extra
probability assumption is used to replace a marked coefficient. -/
theorem off_short_native_injective_relative_debt
    (N d q l r k : ℕ) (G : Graph) (base : Offer)
    (a : ℝ≥0∞) [Fact (a≤1)] (h δ ρ : ℝ)
    (hh : 0<h) (hδ₀ : 0≤δ) (hδ₁ : δ≤1/2) (hρ : 0≤ρ)
    (hDL : q+l+1≤d) (hDR : q+r+1≤d)
    (A : Finset {z // z∈degreeGateNativeMarkedSector N d l r k G}) :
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
    (∀ z∈A,
      let J := offNativeSelectedMarkLift N d l r k G base z.val z.property
      let S := degreeGateLayers T (degreeGateCoverStart z.val.1.1 z.val.1.2 base) d
      let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.val.1.1 z.val.1.2 base) d
      let U := offShortFormalPairSupport S hs J.t J.u J.ht J.hu
      U.card-(U.image S.φ).card=0 ∧ offNativeNested S hs J.t J.u J.ht J.hu=false) →
    |(∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 a.toReal z.val)-
      (A.card:ℝ)*((-1:ℝ)^(l+(r-k))*M)|≤(A.card:ℝ)*(η*M) := by
  intro T hw K C η M hRow hHit hη hG
  apply off_short_sole_alias_sum_relative_tips
  intro z hz
  have ⟨hZero,hFork⟩ := hG z hz
  have hClean := off_native_canonical_injective_raw_atom N d l r k G base z.val z.property
    hZero hFork
  exact off_native_atom_clean_cell_relative N d q l r k G a h δ ρ hh hδ₀ hδ₁ hρ hDL hDR
    hRow hHit hη z.val z.property hClean

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
