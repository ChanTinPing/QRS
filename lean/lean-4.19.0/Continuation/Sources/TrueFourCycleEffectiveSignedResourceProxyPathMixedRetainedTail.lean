module

public import TrueFourCycleEffectiveSignedResourceProxyPathMixedRetainedMask
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeNeutralSlotSimplify
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators Topology
noncomputable section

def effectiveProxyMixedActiveTetra (n : ℕ) (T : Offer) (i : Fin 3)
    (h : PrefixTrace (lowerCommonSteps n)) (t s : ℝ) : ℝ :=
  let r := nativeGateRootOrder T (nativePhysicalRoleSwap i)
  let ri := native_gate_root_order_injective T (nativePhysicalRoleSwap i)
  ∑ z∈range n,nativeTetraCanonicalEffectiveCell n T z r ri ![t,s,s] h

def effectiveProxyMixedNeutralTetra (n : ℕ) (T : Offer) (i : Fin 3)
    (h : PrefixTrace (lowerCommonSteps n)) (s : ℝ) : ℝ :=
  let r := nativeGateRootOrder T (nativePhysicalRoleSwap i)∘nativeNeutralRootPerm
  let ri := (native_gate_root_order_injective T (nativePhysicalRoleSwap i)).comp nativeNeutralRootPerm.injective
  ∑ z∈range n,nativeTetraCanonicalEffectiveCell n T z r ri ![s,s,0] h

/-- The original q/4 stopped effective source, not the same-law
rebased source, loses only the high-power pre-rebase cone tail.
This removal is uniform for all actual outer horizons and all three
root incidences. -/
theorem effective_proxy_mixed_retained_tail (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ h : PrefixTrace (lowerCommonSteps n),
    traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
    ∀ t s : ℝ,t∈Set.Icc (0:ℝ) 1→s∈Set.Icc (0:ℝ) 1→
    let g := host (physicalCompleteGraph n) h
    let T := liveProposals (physicalCompleteOffers n) g
    let S := effectiveProxyMixedRetainedLengths n
    let A (q : CutFace T) i := ∑ j : Fin 2,∑ L∈S,effectiveProxyActualActiveBranch n q.val i j h L t s
    let C (q : CutFace T) i := ∑ L∈S,effectiveProxyActualNeutralBranch n q.val i h L s
    ((∑ q : CutFace T,∑ i : Fin 3,
      |rawProxyNativeΨ n q.val i h t s-(A q i+effectiveProxyMixedActiveTetra n q.val i h t s)|)
      ≤3*(n:ℝ)^(-B)) ∧
    ((∑ q : CutFace T,∑ i : Fin 3,
      |rawProxyNativeC n q.val i h s-(C q i+effectiveProxyMixedNeutralTetra n q.val i h s)|)
      ≤3*(n:ℝ)^(-B)) := by
  classical
  filter_upwards [effective_proxy_native_effective_remove_long B] with n hLong
  intro h hGood t s ht hs g T S A C
  have hT : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
  have hRA (i : Fin 3) :
      (∑ q : CutFace T,
        |rawProxyNativeΨ n q.val i h t s-(A q i+effectiveProxyMixedActiveTetra n q.val i h t s)|)
        ≤(n:ℝ)^(-B) := by
    let r (q : CutFace T) := nativeGateRootOrder q.val (nativePhysicalRoleSwap i)
    let ri (q : CutFace T) := native_gate_root_order_injective q.val (nativePhysicalRoleSwap i)
    have H := hLong h hGood T hT r ri (fun _=>![t,s,s])
      (fun _ j=>by fin_cases j <;> assumption)
    apply le_trans (le_of_eq ?_) H
    refine sum_congr rfl fun q _=>?_
    unfold rawProxyNativeΨ
    rw [raw_proxy_unit_clip_eq ht,raw_proxy_unit_clip_eq hs]
    rw [effective_proxy_mixed_retained_mask_roster n q.val (r q) (ri q) ![t,s,s] h]
    rfl
  have hRC (i : Fin 3) :
      (∑ q : CutFace T,
        |rawProxyNativeC n q.val i h s-(C q i+effectiveProxyMixedNeutralTetra n q.val i h s)|)
        ≤(n:ℝ)^(-B) := by
    let r (q : CutFace T) := nativeGateRootOrder q.val (nativePhysicalRoleSwap i)∘nativeNeutralRootPerm
    let ri (q : CutFace T) :=
      (native_gate_root_order_injective q.val (nativePhysicalRoleSwap i)).comp nativeNeutralRootPerm.injective
    have H := hLong h hGood T hT r ri (fun _=>![s,s,0])
      (fun _ j=>by fin_cases j <;> first | assumption | exact ⟨le_rfl,zero_le_one⟩)
    apply le_trans (le_of_eq ?_) H
    refine sum_congr rfl fun q _=>?_
    unfold rawProxyNativeC
    rw [raw_proxy_unit_clip_eq hs]
    rw [effective_proxy_mixed_retained_mask_roster n q.val (r q) (ri q) ![s,s,0] h]
    congr 2
    rw [Fin.sum_univ_two]
    have h₀ : (0:Fin 2).succ=(1:Fin 3) := rfl
    have h₁ : (1:Fin 2).succ=(2:Fin 3) := rfl
    have hZero : (∑ L∈S,∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,
        if (OwnedMarkedCore.cone v L xs).valid q.val g ((r q) 0).val ∧
          coneSpoke v xs (Fin.last L)=((r q) 2).val
        then nativeConeCanonicalEffectiveCell n q.val v xs (r q) ![s,s,0] h else 0)=0 := by
      apply sum_eq_zero
      intro L _
      apply sum_eq_zero
      intro v _
      apply sum_eq_zero
      intro xs _
      split
      · rename_i hv
        apply effective_proxy_native_neutral_other_zero n q.val v xs (r q) s h hGood
          (hT q.val q.property) hv.1
        intro hOpp
        have he : ((r q) 1).val=((r q) 2).val := hOpp.trans hv.2
        exact (by decide : (1:Fin 3)≠2) ((ri q) (Subtype.ext he))
      · rfl
    rw [h₀,h₁,hZero,add_zero]
    rfl
  constructor
  · rw [sum_comm]
    calc
      _ ≤ ∑ _ : Fin 3,(n:ℝ)^(-B) := sum_le_sum fun i _=>hRA i
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  · rw [sum_comm]
    calc
      _ ≤ ∑ _ : Fin 3,(n:ℝ)^(-B) := sum_le_sum fun i _=>hRC i
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

#print axioms effective_proxy_mixed_retained_tail
end
end JSP960.TrueFourCycle
