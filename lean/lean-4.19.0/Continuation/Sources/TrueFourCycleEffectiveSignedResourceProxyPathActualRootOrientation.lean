module

public import TrueFourCycleEffectiveSignedResourceProxyPathPhysicalSlotsOccupied
public import TrueFourCycleRawProxyNativeSourceSlots
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeOppositeRole
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open Finset
open scoped Classical
noncomputable section

/-- Exactly the active root ordering in the native raw proxy, with
its two possible choices of opposite spoke. -/
def effectiveProxyActualActiveOrientation (i : Fin 3) (alternate : Bool) :
    Equiv.Perm (Fin 3) :=
  (if alternate then swapSecondaryRoot else Equiv.refl _).trans (nativePhysicalRoleSwap i)

/-- The unswapped neutral branch has the distinguished root at its
passive slot, where its horizon is exactly zero. -/
def effectiveProxyActualNeutralOrientation (i : Fin 3) : Equiv.Perm (Fin 3) :=
  nativeNeutralRootPerm.trans (nativePhysicalRoleSwap i)

theorem effective_proxy_active_orientation_distinguished (i : Fin 3) (m : Bool) :
    effectiveProxyActualActiveOrientation i m 0=i := by
  have h : swapSecondaryRoot 0=0 := by decide
  cases m <;> simp [effectiveProxyActualActiveOrientation,h,nativePhysicalRoleSwap]

theorem effective_proxy_neutral_orientation_distinguished (i : Fin 3) :
    effectiveProxyActualNeutralOrientation i 2=i := by
  have h : nativeNeutralRootPerm 2=0 := by decide
  simp [effectiveProxyActualNeutralOrientation,h,nativePhysicalRoleSwap]

theorem effective_proxy_active_chart_matches_actual_roots (T : Offer) (i : Fin 3)
    (alternate : Bool) (j : Fin 3) :
    nativeGateRootOrder T (effectiveProxyActualActiveOrientation i alternate) j =
      nativeGateRootOrder T (nativePhysicalRoleSwap i)
        ((if alternate then swapSecondaryRoot else Equiv.refl _) j) := rfl

theorem effective_proxy_neutral_chart_matches_actual_roots (T : Offer) (i j : Fin 3) :
    nativeGateRootOrder T (effectiveProxyActualNeutralOrientation i) j =
      (nativeGateRootOrder T (nativePhysicalRoleSwap i)∘nativeNeutralRootPerm) j := rfl

#print axioms effective_proxy_active_orientation_distinguished
#print axioms effective_proxy_neutral_orientation_distinguished
end
end JSP960.TrueFourCycle
