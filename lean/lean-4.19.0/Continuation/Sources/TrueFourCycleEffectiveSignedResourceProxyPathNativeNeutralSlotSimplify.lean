module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeActualSlotRoster
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeNeutralOtherZero
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators
noncomputable section

/-- The literal neutral slot has one nontrivial oriented cone
fibre, not two. The counted tetra sector is unchanged. -/
theorem effective_proxy_native_neutral_slot_only_first_opposite
    (n : ℕ) (T : Offer) (i : Fin 3) (h : PrefixTrace (lowerCommonSteps n))
    {s : ℝ} (hs : s∈Set.Icc (0:ℝ) 1)
    (hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    (hT : Eligible (host (physicalCompleteGraph n) h) T) :
    let g := host (physicalCompleteGraph n) h
    let r := nativeGateRootOrder T (nativePhysicalRoleSwap i)∘nativeNeutralRootPerm
    let rI := (native_gate_root_order_injective T (nativePhysicalRoleSwap i)).comp nativeNeutralRootPerm.injective
    let H := range (2*nativeTerminalDepth n+1)
    rawProxyNativeC n T i h s =
      (∑ L∈H,∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,
        if (OwnedMarkedCore.cone v L xs).valid T g (r 0).val ∧
          coneSpoke v xs (Fin.last L)=(r 1).val
        then nativeConeCanonicalEffectiveCell n T v xs r ![s,s,0] h else 0) +
      (∑ z∈range n,nativeTetraCanonicalEffectiveCell n T z r rI ![s,s,0] h) := by
  classical
  intro g r rI H
  rw [effective_proxy_native_actual_neutral_slot_roster n T i h hs]
  change (∑ j : Fin 2,∑ L∈H,∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,
    if (OwnedMarkedCore.cone v L xs).valid T g (r 0).val ∧
      coneSpoke v xs (Fin.last L)=(r j.succ).val
    then nativeConeCanonicalEffectiveCell n T v xs r ![s,s,0] h else 0)+_ = _
  rw [Fin.sum_univ_two]
  have h₀ : (0:Fin 2).succ=(1:Fin 3) := rfl
  have h₁ : (1:Fin 2).succ=(2:Fin 3) := rfl
  rw [h₀,h₁]
  have hZero : (∑ L∈H,∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,
      if (OwnedMarkedCore.cone v L xs).valid T g (r 0).val ∧
        coneSpoke v xs (Fin.last L)=(r 2).val then
      nativeConeCanonicalEffectiveCell n T v xs r ![s,s,0] h else 0)=0 := by
    apply sum_eq_zero
    intro L _
    apply sum_eq_zero
    intro v _
    apply sum_eq_zero
    intro xs _
    split
    · rename_i hh
      apply effective_proxy_native_neutral_other_zero n T v xs r s h hGood hT hh.1
      intro hOpp
      have he : (r 1).val=(r 2).val := hOpp.trans hh.2
      exact (by decide : (1:Fin 3)≠2) (rI (Subtype.ext he))
    · rfl
  rw [hZero,add_zero]

#print axioms effective_proxy_native_neutral_slot_only_first_opposite
end
end JSP960.TrueFourCycle
