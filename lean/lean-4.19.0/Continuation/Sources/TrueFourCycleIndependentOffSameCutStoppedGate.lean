module

public import TrueFourCycleIndependentOffDeeperStripe
public import TrueFourCycleIndependentOffSameCutGateFactors
public import TerminalDegreeLateEnergyPortableGuardClosure
public import TerminalDegreeLateEnergyPortableStripeFamily
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Filter Finset
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture IntegerCut RankPermutation
open scoped Topology Classical
noncomputable section

def offDeepEta : ℝ := 1/10^10
def offDeepM : ℕ := 80000000000
def offDeepA : ℝ := 1/(96*80000000000)
def offDeepGamma : ℝ := 1/(24*80000000000)
def offDeepJ : ℕ := 33

def offDeepWheelGood (n i : ℕ) (g : Graph) : Prop :=
  (portableLiveRowGuard offDeepEta n ((n:ℝ)^(-offDeepA)) i g ∧
    portableBFLBeforeStrips offDeepEta n offDeepM offDeepGamma i g) ∧
  wheelGuard n (actualCut offDeepEta n) (2^(offDeepJ+1)-3) (lowerCommonM₀ n)
    ((n:ℝ)^(-offDeepA/4)) i g

/-- Same stronger stripe and wheels in one actual accepted-prefix event.
The stripe loss is paid only once. -/
theorem off_deep_signed_gate_prefix_tail (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,
      prob (prefixLaw (physicalCompleteOffers n) (actualCut offDeepEta n) (physicalCompleteGraph n))
        (fun w=>decide (¬traceGood (offDeepWheelGood n) 0 (physicalCompleteGraph n) w))
        ≤2*(n:ℝ)^(-q) := by
  filter_upwards [independent_off_fixed_cut_deeper_stripe q hq,
    eventually_portable_live_row_from_strips offDeepEta offDeepA offDeepGamma offDeepM
      (by norm_num [offDeepM]) (by norm_num [offDeepEta]) (by norm_num [offDeepEta])
      (by norm_num [offDeepM,offDeepEta]) (by norm_num [offDeepA,offDeepGamma]),
    t4_eventually_portable_superwheel_gate (a:=offDeepA) (η:=offDeepEta)
      (by norm_num [offDeepA]) (by norm_num [offDeepA,offDeepEta])
      (by norm_num [offDeepEta]) (2^(offDeepJ+1)-3),
    t4_superwheel_error_eventually (2^(offDeepJ+1)-3) q] with n hs hr hw he
  let T := physicalCompleteOffers n
  let H := actualCut offDeepEta n
  let g := physicalCompleteGraph n
  let s := physicalCompleteTrackingState n
  let S (i : ℕ) (G : Graph) := portableBFLBeforeStrips offDeepEta n offDeepM offDeepGamma i G
  let L (i : ℕ) (G : Graph) := portableLiveRowGuard offDeepEta n ((n:ℝ)^(-offDeepA)) i G
  let P (z : TrackingState) := H≤z.index
  have hEq : trackingHit T ∅ P (fun z=>¬S z.index z.graph) H s =
      trackingHit T ∅ P (fun z=>¬sharedBFLStripe n offDeepM offDeepGamma z) H s := by
    apply trackingHit_congr_on_reached_prefix _ ∅ _ _ _ (physicalCompleteStateOK n)
      H H _ (physicalCompleteStateOK_start n) (by simp [s,physicalCompleteTrackingState])
    · intro z v hz hv
      exact physicalCompleteStateOK_next hz (Finset.mem_filter.mp hv).2.1
    · intro z hz hi
      change z.index ≤ actualCut offDeepEta n at hi
      simp only [S,portableBFLBeforeStrips_iff,hi,hz,true_and]
  have hOne : trackingHit T ∅ P (fun z=>¬(L z.index z.graph ∧ S z.index z.graph)) H s≤(n:ℝ)^(-q) := by
    refine (trackingHit_mono T ∅ P _ (fun z=>¬S z.index z.graph) ?_ H s).trans ?_
    · exact fun z hBad hS=>hBad ⟨hr z.index z.graph hS,hS⟩
    · rw [hEq]
      exact hs
  have hWheel := hw S _ hOne
  have hPr : prob (prefixLaw T H g) (fun w=>decide (¬traceGood (offDeepWheelGood n) 0 g w)) =
      prob (actualRankLaw T) (fun r=>!actualRankGate T H g (offDeepWheelGood n) r) := by
    rw [←rank_accepted_prefix_probability T H g (completeInitial_nodup n)]
    apply congrArg (prob (actualRankLaw T))
    funext r
    simp [actualRankGate]
  rw [hPr,two_mul]
  exact hWheel.trans (add_le_add le_rfl he)

#print axioms off_deep_signed_gate_prefix_tail
end
end JSP960.TerminalDegreeAdaptive
