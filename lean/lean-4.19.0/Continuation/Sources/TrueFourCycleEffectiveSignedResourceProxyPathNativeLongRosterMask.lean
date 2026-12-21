module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeLongRosterLiteral
public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedLengthShift
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeDepthSupport
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical BigOperators Topology
noncomputable section

/-- Only nonzero, legal long effective cones are removed. No tetra
is mapped into the cone cutoff. Cells beyond q/4 already vanish. -/
def effectiveProxyLongEffectiveMask (n : ℕ) : OwnedMarkedCore→Prop
  | .cone _ L _=>3≤L ∧ 4*L≤nativeTerminalDepth n ∧ effectiveProxyNativeLongRosterStart n≤L/2
  | .tetra _=>False

set_option maxHeartbeats 8500000 in
/-- Actual finite effective half-brace source after a genuine
positive cutoff. Error is estimated after summing all native seed
incidences, uniformly in the physical horizons. The output remains
on the literal accepted host and the original fixed seed root map. -/
theorem effective_proxy_native_effective_remove_long (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (h : PrefixTrace (lowerCommonSteps n)),
      let g := host (physicalCompleteGraph n) h
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      ∀ (F : Finset Offer), (∀ T∈F,Eligible g T) →
      ∀ (roots : (T : CutFace F)→Fin 3→{e // e∈faceEdges T.val})
        (hRoots : ∀ T,Function.Injective (roots T))
        (t : CutFace F→Fin 3→ℝ), (∀ T j,t T j∈Icc (0:ℝ) 1) →
      let S := nativeOwnedCoreRoster n (nativeTerminalDepth n)
      let f T := nativeEffectiveHalfBraceAtPrefix n T.val (roots T) (hRoots T) (t T) h
      (∑ T : CutFace F,|(∑ C∈S,f T C)-
        (∑ C∈S.filter (fun C=>¬effectiveProxyLongEffectiveMask n C),f T C)|)≤(n:ℝ)^(-B) := by
  classical
  filter_upwards [effective_proxy_native_long_literals_discard B] with n hLong
  intro h g hGood F hF roots hRoots t ht S f
  let isLong := effectiveProxyLongEffectiveMask n
  let q := nativeTerminalDepth n
  let K := (Finset.Icc 1 (2*q-2)).filter
    (fun k=>4*(k+2)≤q ∧ effectiveProxyNativeLongRosterStart n≤(k+2)/2)
  have hK (k : ℕ) (hk : k∈K) :
      4*(k+2)≤nativeTerminalDepth n ∧ effectiveProxyNativeLongRosterStart n≤(k+2)/2 :=
    (mem_filter.mp hk).2
  have hCell (T : CutFace F) :
      (∑ C∈S.filter isLong,|f T C|)=
        ∑ k∈K,∑ v∈range n,∑ xs∈nativeBoundedConeWords n (k+2),
          |nativeConeCanonicalEffectiveCell n T.val v xs (roots T) (t T) h| := by
    let W (L : ℕ) :=
      if 3≤L ∧ 4*L≤q ∧ effectiveProxyNativeLongRosterStart n≤L/2 then
        ∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,
          |nativeConeCanonicalEffectiveCell n T.val v xs (roots T) (t T) h|
      else 0
    rw [sum_filter,effective_proxy_actual_roster_sum]
    have h₀ : ∀ L<3,W L=0 := by intro L hL; unfold W; exact if_neg (fun hh=>Nat.not_lt_of_ge hh.1 hL)
    have hShift := effective_proxy_occupied_native_length_shift (2*q) W h₀
    have hG : (∑ L∈range (2*q+1),∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,
      if isLong (.cone v L xs) then |f T (.cone v L xs)| else 0)=
      ∑ L∈range (2*q+1),W L := by
      apply sum_congr rfl
      intro L _
      by_cases hl : 3≤L∧4*L≤q∧effectiveProxyNativeLongRosterStart n≤L/2
      · simp [W,hl,isLong,effectiveProxyLongEffectiveMask,q,f,nativeEffectiveHalfBraceAtPrefix]
      · simp [W,hl,isLong,effectiveProxyLongEffectiveMask,q,f,nativeEffectiveHalfBraceAtPrefix]
    change (∑ L∈range (2*q+1),_)+(∑ z∈range n,
      if isLong (.tetra z) then |f T (.tetra z)| else 0)=_
    rw [hG,hShift]
    simp only [isLong,effectiveProxyLongEffectiveMask,if_false,sum_const_zero,add_zero]
    rw [show K=(Finset.Icc 1 (2*q-2)).filter
      (fun k=>4*(k+2)≤q∧effectiveProxyNativeLongRosterStart n≤(k+2)/2) by rfl,sum_filter]
    apply sum_congr rfl
    intro k hk
    have h₃ : 3≤k+2 := by have := (Finset.mem_Icc.mp hk).1;omega
    simp only [W,h₃,true_and]
  calc
    _ ≤ ∑ T : CutFace F,∑ C∈S.filter isLong,|f T C| := by
      apply sum_le_sum
      intro T _
      have hSplit := sum_filter_add_sum_filter_not S isLong (f T)
      rw [←hSplit,add_sub_cancel_right]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      simp_rw [hCell]
      exact hLong K h hGood hK F hF roots t ht

#print axioms effective_proxy_native_effective_remove_long
end
end JSP960.TrueFourCycle
