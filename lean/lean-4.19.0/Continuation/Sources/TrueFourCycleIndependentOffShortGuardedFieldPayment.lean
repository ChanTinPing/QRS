module

public import TrueFourCycleIndependentOffShortActualLocalRerootRosterPrice
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

/-- Pass the signed short-arm field bound to the original stopped law.
Only the one-host scalar upper bound is used; local counts and long
trunks need not be sampled independently. -/
theorem off_short_original_guarded_field_payment
    (N i : ℕ) (good : ℕ→Graph→Prop)
    (F R L E : Graph→ℝ) (q S P bR bL bE : ℝ)
    (hq : 0≤q) (hSP : 0≤S*P)
    (hPoint : ∀ G,good i G→F G≤q*(R G+S*P*L G)+E G)
    (hR : guardedHostMean (physicalCompleteOffers N) good R i 0 (physicalCompleteGraph N)≤bR)
    (hL : guardedHostMean (physicalCompleteOffers N) good L i 0 (physicalCompleteGraph N)≤bL)
    (hE : guardedHostMean (physicalCompleteOffers N) good E i 0 (physicalCompleteGraph N)≤bE) :
    guardedHostMean (physicalCompleteOffers N) good F i 0 (physicalCompleteGraph N) ≤
      q*(bR+S*P*bL)+bE := by
  let T := physicalCompleteOffers N
  let g := physicalCompleteGraph N
  refine (off_fresh_short_guarded_host_mono_at_terminal T good F
    (fun G=>q*(R G+S*P*L G)+E G) 0 i g (fun G hg=>hPoint G (by simpa only [Nat.zero_add] using hg))).trans ?_
  rw [degree_gate_guarded_mean_add,guardedHostMean_mul,degree_gate_guarded_mean_add,guardedHostMean_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add hR (mul_le_mul_of_nonneg_left hL hSP)) hq) hE

end
end JSP960.TrueFourCycle
