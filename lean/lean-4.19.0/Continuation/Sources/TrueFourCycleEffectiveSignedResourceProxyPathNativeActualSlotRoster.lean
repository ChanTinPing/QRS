module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualRootOrientation
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeSignedRoster
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival.Timeline
open Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Literal active raw-proxy slot, partitioned by the two actual
opposite resources. The theta source remains on the original
physical prefix and the tetra face cases remain disjoint. -/
theorem effective_proxy_native_actual_active_slot_roster
    (n : ℕ) (T : Offer) (i : Fin 3) (h : PrefixTrace (lowerCommonSteps n))
    {t s : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) :
    let g := host (physicalCompleteGraph n) h
    let r := nativeGateRootOrder T (nativePhysicalRoleSwap i)
    let rI := native_gate_root_order_injective T (nativePhysicalRoleSwap i)
    let H := range (2*nativeTerminalDepth n+1)
    rawProxyNativeΨ n T i h t s =
      (∑ j : Fin 2,∑ L∈H,∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,
        if (OwnedMarkedCore.cone v L xs).valid T g (r 0).val ∧
          coneSpoke v xs (Fin.last L)=(r j.succ).val
        then nativeConeCanonicalEffectiveCell n T v xs r ![t,s,s] h else 0) +
      (∑ z∈range n,nativeTetraCanonicalEffectiveCell n T z r rI ![t,s,s] h) := by
  intro g r rI H
  unfold rawProxyNativeΨ
  rw [raw_proxy_unit_clip_eq ht,raw_proxy_unit_clip_eq hs]
  exact effective_proxy_native_half_brace_roster_by_opposite n T r rI ![t,s,s] h

/-- Literal neutral raw-proxy slot with its actual cyclic comparison
order and a time-zero passive role. We partition before using the
opposite-zero result, so the two roles are not interchangeable. -/
theorem effective_proxy_native_actual_neutral_slot_roster
    (n : ℕ) (T : Offer) (i : Fin 3) (h : PrefixTrace (lowerCommonSteps n))
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    let g := host (physicalCompleteGraph n) h
    let r := nativeGateRootOrder T (nativePhysicalRoleSwap i)∘nativeNeutralRootPerm
    let rI := (native_gate_root_order_injective T (nativePhysicalRoleSwap i)).comp nativeNeutralRootPerm.injective
    let H := range (2*nativeTerminalDepth n+1)
    rawProxyNativeC n T i h s =
      (∑ j : Fin 2,∑ L∈H,∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,
        if (OwnedMarkedCore.cone v L xs).valid T g (r 0).val ∧
          coneSpoke v xs (Fin.last L)=(r j.succ).val
        then nativeConeCanonicalEffectiveCell n T v xs r ![s,s,0] h else 0) +
      (∑ z∈range n,nativeTetraCanonicalEffectiveCell n T z r rI ![s,s,0] h) := by
  intro g r rI H
  unfold rawProxyNativeC
  rw [raw_proxy_unit_clip_eq hs]
  exact effective_proxy_native_half_brace_roster_by_opposite n T r rI ![s,s,0] h

#print axioms effective_proxy_native_actual_active_slot_roster
#print axioms effective_proxy_native_actual_neutral_slot_roster
end
end JSP960.TrueFourCycle
