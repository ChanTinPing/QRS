module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeActualSlotRoster
public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedRosterCollapse
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival.Timeline
open Set Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

def effectiveProxyActualActiveBranch
    (n : ℕ) (T : Offer) (i : Fin 3) (j : Fin 2)
    (h : PrefixTrace (lowerCommonSteps n)) (L : ℕ) (t s : ℝ) : ℝ :=
  let g := host (physicalCompleteGraph n) h
  let r := nativeGateRootOrder T (nativePhysicalRoleSwap i)
  ∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,
    if (OwnedMarkedCore.cone v L xs).valid T g (r 0).val ∧
      coneSpoke v xs (Fin.last L)=(r j.succ).val
    then nativeConeCanonicalEffectiveCell n T v xs r ![t,s,s] h else 0

def effectiveProxyActualNeutralBranch
    (n : ℕ) (T : Offer) (i : Fin 3)
    (h : PrefixTrace (lowerCommonSteps n)) (L : ℕ) (s : ℝ) : ℝ :=
  let g := host (physicalCompleteGraph n) h
  let r := nativeGateRootOrder T (nativePhysicalRoleSwap i)∘nativeNeutralRootPerm
  ∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,
    if (OwnedMarkedCore.cone v L xs).valid T g (r 0).val ∧
      coneSpoke v xs (Fin.last L)=(r 1).val
    then nativeConeCanonicalEffectiveCell n T v xs r ![s,s,0] h else 0

theorem effective_proxy_actual_active_branch_collapse
    (n : ℕ) (T : Offer) (i : Fin 3) (j : Fin 2)
    (h : PrefixTrace (lowerCommonSteps n)) (L : ℕ) (t s : ℝ) :
    let g := host (physicalCompleteGraph n) h
    let r := nativeGateRootOrder T (nativePhysicalRoleSwap i)
    ∀ (_hSort : ∀ e∈g.toFinset,e.1<e.2) (_hBound : ∀ e∈g.toFinset,e.2<n)
      (u : GraphVertex g) (a b : effectivePhysicalSpoke g u),
      a.val.val=(r 0).val→b.val.val=(r j.succ).val→a.val.val≠b.val.val→
      effectiveProxyActualActiveBranch n T i j h L t s =
        ∑ xs∈nativeBoundedConeWords n L,
          if (OwnedMarkedCore.cone u.val L xs).valid T g (r 0).val ∧
            coneSpoke u.val xs (Fin.last L)=(r j.succ).val
          then nativeConeCanonicalEffectiveCell n T u.val xs r ![t,s,s] h else 0 := by
  intro g r hSort hBound u a b ha hb hNe
  unfold effectiveProxyActualActiveBranch
  simpa only [ha,hb] using effective_proxy_occupied_roster_anchor_collapse
    hSort hBound u a b T hNe
    (fun v xs=>nativeConeCanonicalEffectiveCell n T v xs r ![t,s,s] h)

theorem effective_proxy_actual_neutral_branch_collapse
    (n : ℕ) (T : Offer) (i : Fin 3)
    (h : PrefixTrace (lowerCommonSteps n)) (L : ℕ) (s : ℝ) :
    let g := host (physicalCompleteGraph n) h
    let r := nativeGateRootOrder T (nativePhysicalRoleSwap i)∘nativeNeutralRootPerm
    ∀ (_hSort : ∀ e∈g.toFinset,e.1<e.2) (_hBound : ∀ e∈g.toFinset,e.2<n)
      (u : GraphVertex g) (a b : effectivePhysicalSpoke g u),
      a.val.val=(r 0).val→b.val.val=(r 1).val→a.val.val≠b.val.val→
      effectiveProxyActualNeutralBranch n T i h L s =
        ∑ xs∈nativeBoundedConeWords n L,
          if (OwnedMarkedCore.cone u.val L xs).valid T g (r 0).val ∧
            coneSpoke u.val xs (Fin.last L)=(r 1).val
          then nativeConeCanonicalEffectiveCell n T u.val xs r ![s,s,0] h else 0 := by
  intro g r hSort hBound u a b ha hb hNe
  unfold effectiveProxyActualNeutralBranch
  simpa only [ha,hb] using effective_proxy_occupied_roster_anchor_collapse
    hSort hBound u a b T hNe
    (fun v xs=>nativeConeCanonicalEffectiveCell n T v xs r ![s,s,0] h)

#print axioms effective_proxy_actual_active_branch_collapse
#print axioms effective_proxy_actual_neutral_branch_collapse
end
end JSP960.TrueFourCycle
