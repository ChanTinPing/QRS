module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeActiveCell
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeNeutralCell
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- For each valid ordered core there is exactly one opposite logical
resource, even though one distinguished active resource allows both
possibilities across its different cones. This partition is taken
before applying the occupied signed arm bound. -/
theorem effective_proxy_native_cone_opposite_role
    {T : Offer} {L : ℕ} {g : Graph}
    (roots : Fin 3→{e // e∈faceEdges T}) (hInj : Function.Injective roots)
    (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (hValid : (OwnedMarkedCore.cone v L xs).valid T g (roots 0).val) :
    ((roots 1).val=coneSpoke v xs (Fin.last L)) ≠
      ((roots 2).val=coneSpoke v xs (Fin.last L)) := by
  have hVInj : Function.Injective (fun j=>(roots j).val) :=
    fun i j hij=>hInj (Subtype.ext hij)
  have hSeed (i : Fin 3) : (roots i).val∈conePathSeed v xs := by
    rw [←hValid.2.2.2.1]
    exact (roots i).2
  have hFirst : (roots 0).val=coneSpoke v xs 0 := hValid.2.2.2.2.2.1
  have hOpp := (native_cone_comparison_order_exact
    (fun i=>(roots i).val) v xs hVInj hSeed hFirst).2.1
  by_cases h : (roots 1).val=coneSpoke v xs (Fin.last L)
  · intro hb
    have h₂ : (roots 2).val=coneSpoke v xs (Fin.last L) := hb ▸ h
    exact (by decide : (1:Fin 3)≠2) (hVInj (h.trans h₂.symm))
  · have he : swapSecondaryRoot 1=2 := by decide
    have h₂ : (roots 2).val=coneSpoke v xs (Fin.last L) := by
      simpa only [nativeConeComparisonOrder,ite_eq_right h,he] using hOpp
    intro hh
    exact h (hh.symm ▸ h₂)

/-- Active grouped sum over actual cores may split by two opposite
choices, but must not take abs cell-by-cell before each choice sums. -/
theorem effective_proxy_active_opposite_role_sum
    {X : Type*} (s : Finset X) (isFirst : X→Prop) (v : X→ℝ) :
    |∑ x∈s,v x|≤
      |∑ x∈s.filter isFirst,v x|+|∑ x∈s.filter (fun x=>¬isFirst x),v x| := by
  classical
  rw [←sum_filter_add_sum_filter_not s isFirst v]
  exact abs_add_le _ _

#print axioms effective_proxy_native_cone_opposite_role
end
end JSP960.TrueFourCycle
