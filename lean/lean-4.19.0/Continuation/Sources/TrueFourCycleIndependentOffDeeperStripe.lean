module

public import TerminalDegreeLateEnergyPortableT4Guard
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Filter Finset
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut
open scoped Topology Classical
noncomputable section

/-- Keep the physical horizon fixed at κ, independently of the larger
ladder-depth parameter. This is the actual complete accepted chain. -/
theorem independent_off_fixed_cut_deeper_stripe (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z=>actualCut (1/10^10:ℝ) N≤z.index)
        (fun z=>¬sharedBFLStripe N 80000000000 (1/(24*80000000000:ℝ)) z)
        (actualCut (1/10^10:ℝ) N) (physicalCompleteTrackingState N) ≤(N:ℝ)^(-q) := by
  apply eventually_portableBFL_unconditional_from_physical 80000000000
    (γ':=1/(48*80000000000:ℝ)) (a:=1/(96*80000000000:ℝ))
    (η:=1/(96*80000000000:ℝ)) (ηD:=1/(96*80000000000:ℝ))
    (ηS:=1/(96*80000000000:ℝ)) (ε:=1/(6*80000000000:ℝ))
    (bPow:=1/(6*80000000000:ℝ))
  case hPhys =>
    apply eventually_bflRole_portable_closed_physical_drift 80000000000 <;> norm_num
  all_goals first | exact hq | norm_num

/-- Two local-width charges fit the thinnest power budget even
with one X³ private-regression loss, v≤κ/1000. -/
theorem independent_off_deeper_stripe_double_margin (v : ℝ)
    (hv : v≤(1/10^10:ℝ)/1000) :
    2*(1/80000000000-1/(24*80000000000))+3*v-(1/10^10) ≤ -(1/10^10:ℝ)/2 := by
  norm_num at hv ⊢
  linarith

#print axioms independent_off_fixed_cut_deeper_stripe
end
end JSP960.TerminalDegreeAdaptive
