module

public import TerminalDegreeLateEnergyPortableStripeClose
public import TerminalDegreeLateEnergyPortableGuardClosure
public import TerminalDegreeLateEnergyPortableLimit
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Filter Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation IntegerCut
open scoped Topology Classical
noncomputable section

def lateDegreeThinEta : ℝ := 1/100000000000000000
def lateDegreeThinM : ℕ := 100000000000000000
def lateDegreeThinGamma : ℝ := 1/(24*(lateDegreeThinM:ℝ))
def lateDegreeThinA : ℝ := lateDegreeThinGamma/4
def lateDegreeThinDelta : ℝ := 1/1000000000000000
abbrev lateDegreeThinJ : ℕ := 56
abbrev lateDegreeThinK : ℕ := 10^40

theorem late_degree_thin_actual_stripe_tail (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,trackingHit (physicalCompleteOffers N) ∅
      (fun z=>actualCut lateDegreeThinEta N≤z.index)
      (fun z=>¬sharedBFLStripe N lateDegreeThinM lateDegreeThinGamma z)
      (actualCut lateDegreeThinEta N) (physicalCompleteTrackingState N) ≤(N:ℝ)^(-q) := by
  apply eventually_portableBFL_unconditional_from_physical lateDegreeThinM
    (γ':=lateDegreeThinGamma/2) (a:=lateDegreeThinA) (η:=lateDegreeThinA)
    (ηD:=lateDegreeThinA) (ηS:=lateDegreeThinA) (ε:=1/(6*(lateDegreeThinM:ℝ)))
    (bPow:=1/(6*(lateDegreeThinM:ℝ)))
  case hPhys =>
    apply eventually_bflRole_portable_closed_physical_drift lateDegreeThinM
    all_goals norm_num [lateDegreeThinM,lateDegreeThinEta,lateDegreeThinGamma,lateDegreeThinA]
  all_goals first | exact hq | norm_num [lateDegreeThinM,lateDegreeThinEta,lateDegreeThinGamma,lateDegreeThinA]

def lateDegreeThinPredTail (base : Offer) (n : ℕ) :=
  prob (prefixLaw (physicalCompleteOffers n) (actualCut lateDegreeThinEta n) (physicalCompleteGraph n))
    (fun w=>decide (traceGood (lateDegreePortableGuard lateDegreeThinEta lateDegreeThinA lateDegreeThinJ n)
      0 (physicalCompleteGraph n) w ∧ (n:ℝ)^(3/2+lateDegreeThinDelta)/4<
      terminalVectorEnergy (lateDegreePredictor n (host (physicalCompleteGraph n) w)
        (lateDegreeRootPay n base (host (physicalCompleteGraph n) w)))))

theorem late_degree_thin_actual_full_guard_tail (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,
      prob (prefixLaw (physicalCompleteOffers n) (actualCut lateDegreeThinEta n) (physicalCompleteGraph n))
        (fun w=>decide (¬traceGood
          (lateDegreePortableGuard lateDegreeThinEta lateDegreeThinA lateDegreeThinJ n)
          0 (physicalCompleteGraph n) w)) ≤4*(n:ℝ)^(-q) := by
  have hGuard := eventually_portable_terminal_guard_from_strips lateDegreeThinEta lateDegreeThinA
    (lateDegreeThinA/2) lateDegreeThinGamma lateDegreeThinM lateDegreeThinJ
    (by norm_num [lateDegreeThinM]) (by norm_num [lateDegreeThinEta]) (by norm_num [lateDegreeThinEta])
    (by norm_num [lateDegreeThinEta,lateDegreeThinM])
    (by norm_num [lateDegreeThinA,lateDegreeThinGamma,lateDegreeThinM])
    (by norm_num [lateDegreeThinA,lateDegreeThinGamma,lateDegreeThinM])
    (by norm_num [lateDegreeThinA,lateDegreeThinGamma,lateDegreeThinM])
    (by norm_num [lateDegreeThinA,lateDegreeThinGamma,lateDegreeThinM])
    (by norm_num [lateDegreeThinA,lateDegreeThinGamma,lateDegreeThinM,lateDegreeThinEta]) q
  filter_upwards [hGuard,late_degree_thin_actual_stripe_tail q hq] with n hg hs
  have hEq : trackingHit (physicalCompleteOffers n) ∅ (fun z=>actualCut lateDegreeThinEta n≤z.index)
      (fun z=>¬portableBFLBeforeStrips lateDegreeThinEta n lateDegreeThinM lateDegreeThinGamma z.index z.graph)
      (actualCut lateDegreeThinEta n) (physicalCompleteTrackingState n) =
    trackingHit (physicalCompleteOffers n) ∅ (fun z=>actualCut lateDegreeThinEta n≤z.index)
      (fun z=>¬sharedBFLStripe n lateDegreeThinM lateDegreeThinGamma z)
      (actualCut lateDegreeThinEta n) (physicalCompleteTrackingState n) := by
    apply trackingHit_congr_on_reached_prefix _ ∅ _ _ _ (physicalCompleteStateOK n)
      (actualCut lateDegreeThinEta n) (actualCut lateDegreeThinEta n) _
      (physicalCompleteStateOK_start n) (by simp [physicalCompleteTrackingState])
    · intro z v hz hv
      exact physicalCompleteStateOK_next hz (Finset.mem_filter.mp hv).2.1
    · intro z hz hi
      simp only [portableBFLBeforeStrips_iff,hi,hz,true_and]
  rw [hEq] at hg
  linarith only [hg,hs]

set_option maxHeartbeats 2000000 in
theorem native_actual_terminal_degree_energy_thin_from_predictor (base : Offer)
    (hPred : Tendsto (lateDegreeThinPredTail base) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ=>prob (nativeRankSampleLaw n)
      (fun r=>decide ((n:ℝ)^(3/2+lateDegreeThinDelta)<nativeActualTerminalEnergy n r))) atTop (𝓝 0) := by
  apply native_actual_terminal_degree_energy_portable_limit (a:=lateDegreeThinA) (η:=lateDegreeThinEta)
    (δ:=lateDegreeThinDelta) _ _ _ _ _ lateDegreeThinJ lateDegreeThinK _ _ _ base _ hPred
  all_goals try norm_num [lateDegreeThinM,lateDegreeThinEta,lateDegreeThinGamma,lateDegreeThinA,lateDegreeThinDelta]
  have h := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (4:ℝ))
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall (fun n=>sum_nonneg (fun w hw=>mul_nonneg
      ((prefixLaw (physicalCompleteOffers n) (actualCut lateDegreeThinEta n) (physicalCompleteGraph n)).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num)))
  · have hA : lateDegreeThinA=(1:ℝ)/9600000000000000000 := by
      norm_num [lateDegreeThinA,lateDegreeThinGamma,lateDegreeThinM]
    simpa [Function.comp_def,hA,lateDegreeThinEta] using late_degree_thin_actual_full_guard_tail 1 (by norm_num)

#print axioms late_degree_thin_actual_stripe_tail
#print axioms late_degree_thin_actual_full_guard_tail
#print axioms native_actual_terminal_degree_energy_thin_from_predictor
end
end JSP960.TerminalDegreeAdaptive
