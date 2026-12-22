module

public import TrueFourCycleNativeTerminalPhysicalEndpoint
public import BookPrivateCavityIntegerSuperWheel
public import TrueFourCycleInducedTracker
public import BookJointSurvivalCanonicalWheelGate
@[expose] public section

/-! Canonical high-probability prefix shared by the actual noisy
suffix and the annealed support price. The all-pair/degree/cycle
inputs are genuine accepted-history events. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.AnnealFixed JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity Filter
open scoped BigOperators Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeC4Stripe (n i : ℕ) (G : Graph) : Prop :=
  sharedBFLBeforeStrips n canonicalBFLM canonicalBFLGamma i G

def nativeC4Wheels (n i : ℕ) (G : Graph) : Prop :=
  wheelGuard n (lowerCommonSteps n) (sharedWheelOrder-3) (lowerCommonM₀ n) ((n:ℝ)^(-nativeC4CutA/4)) i G

def nativeC4DegreeBad (n i : ℕ) (G : Graph) : Prop :=
  sharedBFLDegreeBad n canonicalBFLError ⟨G,i,fun _ => 0,fun _ => 0⟩

def nativeC4WheelBase (n i : ℕ) (G : Graph) : Prop :=
  nativeC4Stripe n i G ∧ nativeC4Wheels n i G

def nativeC4Base (n i : ℕ) (G : Graph) : Prop :=
  nativeC4WheelBase n i G ∧ ¬nativeC4DegreeBad n i G

def nativeC4Strong (n : ℕ) : ℕ→Graph→Prop := sharedEnhancedGuard n (nativeC4Base n)

theorem native_c4_trace_endpoint (good : ℕ→Graph→Prop) {steps i : ℕ} {g : Graph}
    (w : PrefixTrace steps) (h : traceGood good i g w) :
    good (i+steps) (host g w) := by
  induction steps generalizing i g with
  | zero => exact h
  | succ k ih =>
    obtain ⟨t,w⟩ := w
    obtain ⟨_,_,ht⟩ := h
    simpa only [Nat.add_assoc,show 1+k=k+1 by omega] using! ih w ht

theorem traceGood_pair_guard {P Q : ℕ→Graph→Prop} {steps i : ℕ} {g : Graph}
    (w : PrefixTrace steps) :
    traceGood (fun i G => P i G ∧ Q i G) i g w ↔ traceGood P i g w ∧ traceGood Q i g w := by
  induction steps generalizing i g with
  | zero => rfl
  | succ k ih =>
    obtain ⟨t,w⟩ := w
    simp only [traceGood,ih]
    tauto

theorem eventually_native_c4_stripe_live :
    ∀ᶠ n : ℕ in atTop,∀ i G,nativeC4Stripe n i G →
      canonicalLiveRowGuard n ((n:ℝ)^(-nativeC4CutA)) i G := by
  have hM : 3≤canonicalBFLM := by norm_num [canonicalBFLM]
  have hMcut : 1/(canonicalBFLM:ℝ)≤1/10000000000 := by norm_num [canonicalBFLM]
  have ha : nativeC4CutA<canonicalBFLGamma := by
    norm_num [nativeC4CutA,canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  have hAbs := eventual_const_rpow_absorption (c:=bflSignedWeight canonicalBFLM 1 0)
    (a:=(-canonicalBFLGamma)) (b:=(-nativeC4CutA)) (by linarith)
  filter_upwards [hAbs,eventually_sharedBFL_liveRow_defect canonicalBFLM hM hMcut canonicalBFLGamma]
    with n hAbs hLive
  intro i G h
  let z : TrackingState := ⟨G,i,fun _ => 0,fun _ => 0⟩
  obtain ⟨hI,hS,hStripe⟩ := (sharedBFLBeforeStrips_iff n canonicalBFLM canonicalBFLGamma z).mp h
  refine ⟨hI,hS,?_⟩
  intro e he
  exact (hLive z hS hI hStripe e he).trans (mul_le_mul_of_nonneg_right hAbs (by
    unfold wheelCutDensity; positivity))

theorem eventually_native_c4_stripe_fail (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,
      trackingHit (physicalCompleteOffers n) ∅ (fun z => lowerCommonSteps n≤z.index)
        (fun z => ¬nativeC4Stripe n z.index z.graph) (lowerCommonSteps n)
        (physicalCompleteTrackingState n)≤(n:ℝ)^(-q) := by
  filter_upwards [eventually_bflRole_canonical_stripe_tail q hq] with n h
  let T := physicalCompleteOffers n
  let H := lowerCommonSteps n
  let S (z : TrackingState) := H≤z.index
  let R := physicalCompleteStateOK n
  let s := physicalCompleteTrackingState n
  let P (z : TrackingState) := ¬nativeC4Stripe n z.index z.graph
  let Q (z : TrackingState) := ¬sharedBFLStripe n canonicalBFLM canonicalBFLGamma z
  have hEq : trackingHit T ∅ S P H s=trackingHit T ∅ S Q H s := by
    apply trackingHit_congr_on_reached_prefix T ∅ S P Q R H H s (physicalCompleteStateOK_start n)
      (by simp [s,physicalCompleteTrackingState])
    · intro z a hz ha
      exact physicalCompleteStateOK_next hz (Finset.mem_filter.mp ha).2.1
    · intro z hz hi
      change (¬sharedBFLBeforeStrips n canonicalBFLM canonicalBFLGamma z.index z.graph) ↔ _
      rw [sharedBFLBeforeStrips_iff]
      exact not_congr ⟨fun h => h.2.2,fun h => ⟨hi,hz,h⟩⟩
  exact hEq.le.trans h

theorem eventually_native_c4_base_data :
    ∀ᶠ n : ℕ in atTop,
      SharedCutBaseData n (nativeC4CutA/4) ((n:ℝ)^(-nativeC4CutA))
        (physicalCompleteOffers n) (physicalCompleteGraph n) (nativeC4Base n) := by
  filter_upwards [eventually_native_c4_stripe_live,eventually_ge_atTop (12:ℕ)] with n hLive hn
  have h := canonical_complete_base_data hn (nativeC4CutA/4) ((n:ℝ)^(-nativeC4CutA))
  have hImp (i : ℕ) (G : Graph) (hG : nativeC4Base n i G) :
      canonicalBaseGuard n (nativeC4CutA/4) ((n:ℝ)^(-nativeC4CutA)) i G :=
    canonical_live_and_wheel_implies_base n nativeC4CutA i G ⟨hLive i G hG.1.1,hG.1.2⟩
  exact ⟨h.startNodup,h.fullSize,h.startLabel,
    fun i G hG => h.point i G (hImp i G hG),
    fun G hG => h.terminalPool G (hImp _ G hG),
    fun G hG => h.wheelCounts G (hImp _ G hG)⟩

end
end JSP960.TrueFourCycle

