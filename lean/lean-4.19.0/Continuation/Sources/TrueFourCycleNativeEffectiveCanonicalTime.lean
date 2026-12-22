module

public import TrueFourCycleNativeEffectiveTimeMeasurable
public import TrueFourCycleNativeConeCanonicalCell
@[expose] public section

/-! The canonical existential configuration can be selected
once at zero horizon. Its effective port laws depend only on the
physical edge labels, not the record used to prove the port rows
or the (possibly nonmeasurable) choice of a witness at a new time. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

namespace NativeConeCfg
variable {Root : Type*} {g : Graph} {os : List Offer} {B q n row L v : ℕ}
variable {xs : Fin (L+1)↪ℕ} {ban : Finset Offer} {κ : ℝ}

def effectiveScoreAt
    (y : NativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ)) (t : Fin 3→ℝ) : ℝ :=
  if q<4*L then 0 else
    effectivePassiveConeMoment (fun _=>clockMeasure)
      (fun i=>nativeEffectivePortLifeLaw (os:=os) (B:=B) ban (q/2-1) (nativePathPort y.spoke y.rim i))
      (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban (q/2-1) y.e₂) (t 0) (t 1) (t 2)

theorem scoreAt_eq_of_same_ports
    (y z : NativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ)) (t : Fin 3→ℝ) :
    y.effectiveScoreAt t=z.effectiveScoreAt t := by
  have hs : y.spoke=z.spoke := funext (fun _=>Subtype.ext rfl)
  have hr : y.rim=z.rim := funext (fun _=>Subtype.ext rfl)
  have hc : y.e₂=z.e₂ := Subtype.ext (y.h2.trans z.h2.symm)
  unfold effectiveScoreAt
  rw [hs,hr,hc]

theorem measurable_scoreAt
    {X : Type*} [MeasurableSpace X]
    (y : NativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ))
    (t : X→Fin 3→ℝ) (ht : ∀ j,Measurable (fun z=>t z j)) :
    Measurable (fun x=>y.effectiveScoreAt (t x)) := by
  unfold effectiveScoreAt
  by_cases hL : q<4*L
  · simp only [ite_eq_left hL,measurable_const]
  · simp only [ite_eq_right hL]
    let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
    let ν (i : EffectivePathLifeKey L) := nativeEffectivePortLifeLaw (os:=os) (B:=B)
      ban (q/2-1) (nativePathPort y.spoke y.rim i)
    let ρ := nativeEffectivePortLifeLaw (os:=os) (B:=B) ban (q/2-1) y.e₂
    let : ∀ i,IsProbabilityMeasure (ν i) :=
      fun i=>native_effective_port_life_probability _ _ _
    let : IsProbabilityMeasure ρ := native_effective_port_life_probability _ _ _
    exact effective_passive_cone_measurable_horizons (fun _=>clockMeasure) ν ρ
      (fun x=>t x 0) (fun x=>t x 1) (fun x=>t x 2) (ht 0) (ht 1) (ht 2)

end NativeConeCfg

set_option maxHeartbeats 17000000 in
theorem eventually_native_canonical_effective_cone_time_measurable :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (L v : ℕ) (xs : Fin (L+1)↪ℕ)
      (roots : Fin 3→{e // e∈faceEdges T})
      (h : PrefixTrace (lowerCommonSteps n)),
      Measurable (fun t : Fin 3→ℝ=>nativeConeCanonicalEffectiveCell n T v xs roots t h) := by
  classical
  filter_upwards [eventually_canonical_native_long_ordinary_cfg_is_actual,
    eventually_canonical_native_C4_handoff] with n hO hH
  intro T L v xs roots h
  let g := physicalCompleteGraph n
  let G := host g h
  let good := traceGood (nativeC4Strong n) 0 g h ∧ Eligible G T ∧
    (OwnedMarkedCore.cone v L xs).valid T G (roots 0).val
  by_cases hGood : good
  · have hEnd : nativeC4Strong n (lowerCommonSteps n) G := by
      simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hGood.1
    have hHost : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) G :=
      (hH _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
    obtain ⟨hL,hv,_,hT,hI,_,_⟩ := hGood.2.2
    obtain ⟨y₀,_,_⟩ := hO T L v xs (fun _=>0) h hL hv hHost hT hI
    have hTf (t : Fin 3→ℝ) : nativeConeCanonicalEffectiveCell n T v xs roots t h=
        NativeConeCfg.effectiveScoreAt y₀ (nativeConeCanonicalHorizons roots t v xs) := by
      obtain ⟨y,hy,ht⟩ := hO T L v xs (nativeConeCanonicalHorizons roots t v xs) h hL hv hHost hT hI
      unfold nativeConeCanonicalEffectiveCell
      dsimp only
      rw [ite_eq_left hGood,hy]
      change NativeConeCfg.effectiveScoreAt y y.t=NativeConeCfg.effectiveScoreAt y₀ _
      rw [ht]
      exact NativeConeCfg.scoreAt_eq_of_same_ports y y₀ _
    simp_rw [hTf]
    exact NativeConeCfg.measurable_scoreAt y₀ (fun t=>nativeConeCanonicalHorizons roots t v xs)
      (fun j=>measurable_pi_apply (nativeConeComparisonOrder (fun i=>(roots i).val) v xs j))
  · have hZero (t : Fin 3→ℝ) : nativeConeCanonicalEffectiveCell n T v xs roots t h=0 := by
      unfold nativeConeCanonicalEffectiveCell
      dsimp only
      rw [ite_eq_right hGood]
    simp_rw [hZero]
    exact measurable_const

end
end JSP960.TrueFourCycle
