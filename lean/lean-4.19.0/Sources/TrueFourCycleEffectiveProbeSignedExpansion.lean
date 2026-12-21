module

public import TrueFourCycleEffectiveNativeProbeReflection
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def effectiveProbeEventWeight {X : Type*} (s : Set X) (x : X) : ℝ :=
  if x∈s then 1 else 0

theorem effective_bool_eq_event_weight {X : Type*} (s : Set X) (x : X) (b : Bool)
    (h : x∈s ↔ b=true) : pathBoolWeight b=effectiveProbeEventWeight s x := by
  cases b <;> simp_all [effectiveProbeEventWeight,pathBoolWeight]

theorem effective_left_endpoint_signed_event_expansion {L : ℕ} (P : SeparatedEffectivePath L) (t : ℝ) :
    pathBoolWeight (effectivePathEndpoint (P.spokeDeaths 0) P.leftSteps t) =
      ∑ k : Fin (L+1),(-1:ℝ)^k.val*effectiveProbeEventWeight (EffectiveLeftProbeEvent k.val t) P.probeTape := by
  let ps := fullEffectivePathPrefixes (P.spokeDeaths 0) P.leftSteps t
  have hLen : ps.length=L+1 := by
    simp [ps,fullEffectivePathPrefixes,weightedPathProbeEntries_length,SeparatedEffectivePath.leftSteps]
  rw [effectivePathEndpoint_exact_prefix_sum]
  change (∑ k : Fin ps.length,_) = _
  refine Fintype.sum_equiv (finCongr hLen) _ _ ?_
  intro k
  have hk : k.val≤L := by have H := k.isLt; omega
  have hk' : k.val≤P.leftSteps.length := by simpa [SeparatedEffectivePath.leftSteps] using hk
  change (-1:ℝ)^k.val*ps.get k= (-1:ℝ)^k.val*
    effectiveProbeEventWeight (EffectiveLeftProbeEvent k.val t) P.probeTape
  congr 1
  rw [List.get_eq_getElem]
  exact (effective_native_full_probe_entry_is_bool _ _ _ _ hk').trans
    (effective_bool_eq_event_weight _ _ _ (effective_left_probe_tape_iff hk P t))

theorem effective_right_endpoint_signed_event_expansion {L : ℕ} (P : SeparatedEffectivePath L) (t : ℝ) :
    pathBoolWeight (effectivePathEndpoint (P.spokeDeaths (Fin.last L)) P.rightSteps t) =
      ∑ k : Fin (L+1),(-1:ℝ)^k.val*effectiveProbeEventWeight (EffectiveRightProbeEvent k.val t) P.probeTape := by
  let ps := fullEffectivePathPrefixes (P.spokeDeaths (Fin.last L)) P.rightSteps t
  have hLen : ps.length=L+1 := by
    simp [ps,fullEffectivePathPrefixes,weightedPathProbeEntries_length,SeparatedEffectivePath.rightSteps]
  rw [effectivePathEndpoint_exact_prefix_sum]
  change (∑ k : Fin ps.length,_) = _
  refine Fintype.sum_equiv (finCongr hLen) _ _ ?_
  intro k
  have hk : k.val≤L := by have H := k.isLt; omega
  have hk' : k.val≤P.rightSteps.length := by simpa [SeparatedEffectivePath.rightSteps] using hk
  change (-1:ℝ)^k.val*ps.get k= (-1:ℝ)^k.val*
    effectiveProbeEventWeight (EffectiveRightProbeEvent k.val t) P.probeTape
  congr 1
  rw [List.get_eq_getElem]
  exact (effective_native_full_probe_entry_is_bool _ _ _ _ hk').trans
    (effective_bool_eq_event_weight _ _ _ (effective_right_probe_tape_iff hk P t))

#print axioms effective_left_endpoint_signed_event_expansion
#print axioms effective_right_endpoint_signed_event_expansion
end
end JSP960.TrueFourCycle
