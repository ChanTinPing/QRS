module

public import TrueFourCycleEffectiveSignedResourceProxyActualTripleWindow
public import TrueFourCycleEffectiveSignedResourceProxyTwoStepSimple
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Exact physical rooted simple path budget. Normalized link weights
already charge D^{-(k+2)}, and only k ordinary row factors are paid. -/
theorem effective_proxy_accepted_simple_roster_bound {n r i k : ℕ} {a : ℝ} {g : Graph}
    (hn : 12≤n) (hLate : JSP960.BookSingleSurvival.IntegerCut.actualCut (1/7) n ≤ i)
    (hg : degreeGateStrongPrefix n r a i g) (center : GraphVertex g)
    (u v : effectivePhysicalSpoke g center)
    (ok : (Fin k→effectivePhysicalSpoke g center)→effectivePhysicalSpoke g center→Prop)
    (hOk : ∀ x y,ok x y→effectiveWalkTarget u x≠v) :
    let D := sharedBFLD n i
    let ζ := nativeDegreeMovingStripe n i
    let A := effectivePhysicalLink g center D
    (∑ p : (Fin k→effectivePhysicalSpoke g center)×effectivePhysicalSpoke g center,
      if ok p.1 p.2 then
        (∏ j : Fin k,effectiveWalkStep (fun _=>A) u p.1 j 0)*A (effectiveWalkTarget u p.1) p.2*A p.2 v
        else 0)≤(1+ζ)^k*((r:ℝ)/D^2) := by
  intro D ζ A
  obtain ⟨hA,hRow,h₂⟩ := effective_proxy_accepted_link_local_cap hn hLate hg center
  have hi : i≤lowerCommonSteps n := hg.1.1.1.1
  have hζ : 0≤ζ := (one_div_nonneg.mpr (Real.sqrt_nonneg _)).trans (native_moving_stripe_pointwise n hn i hi).2.2.2.1
  exact effective_proxy_two_step_on_simple_roster A k u v ok
    (by positivity) (by positivity) hA hRow h₂ hOk

#print axioms effective_proxy_accepted_simple_roster_bound
end
end JSP960.TrueFourCycle
