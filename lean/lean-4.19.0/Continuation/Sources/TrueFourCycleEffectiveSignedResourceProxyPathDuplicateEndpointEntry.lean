module

public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicateTermMatrix
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 8000000 in
theorem effective_proxy_duplicate_endpoint_entry
    (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (m i)] [∀ i j,IsProbabilityMeasure (r i j)]
    (hSym : ∀ i j,r i j=r j i)
    (hm : ∀ i,Continuous (offLifetimeTail (m i))) (hr : ∀ i j,Continuous (offLifetimeTail (r i j)))
    (p k q : ℕ) (u v : I)
    {D U V : ℝ} (hD : 0<D) (hU : 0≤U) (hV : 0≤V)
    (ht : effectiveLinkPhysicalTime D U≤1) (hs : effectiveLinkPhysicalTime D V≤1) :
    let L := EffectiveProxyDuplicateLength p k q
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    let W := fun z a b=>effectiveLinkPhaseRate D z *
      effectiveLifetimeTransition m r (effectiveLinkPhysicalTime D z) a b
    let F := fun z=> -(effectiveMatrixCLM (I:=I) (W z))
    let μ := (effectiveOrderedPhaseMeasure (k+1) U).prod (effectiveOrderedPhaseMeasure (k+1) V)
    (∀ z∈Icc 0 (max U V),∀ a b,|W z a b|≤1) →
    (∑ P : {P : Fin (L+1)→I // P 0=u ∧ P (Fin.last L)=v},
      let ν := effectiveLabelPathLifetimes P.val m r
      let A := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
      (A (EffectiveLeftProbeEvent (p+(k+1)) t)).toReal *
        (A (EffectiveRightProbeEvent (q+(k+1)) s)).toReal) =
      (offLifetimeTail (m u) t*offLifetimeTail (m v) s) *
      effectiveEntryIntegral μ (fun z=>
        effectiveOperatorMatrix (orderedLinkDyson false (z.1 0) F (fun _=>1) p U) *
        effectiveDuplicatePathProduct W W (k+1) z.1 (fun j=>z.2 j.rev) *
        (effectiveOperatorMatrix (orderedLinkDyson false (z.2 0) F (fun _=>1) q V))ᵀ) u v := by
  intro L t s W F μ hCap
  let f := fun P : Fin (L+1)→I=>
    let ν := effectiveLabelPathLifetimes P m r
    let A := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
    (A (EffectiveLeftProbeEvent (p+(k+1)) t)).toReal *
      (A (EffectiveRightProbeEvent (q+(k+1)) s)).toReal
  change (∑ P : {P : Fin (L+1)→I // P 0=u ∧ P (Fin.last L)=v},f P.val)=_
  rw [effective_proxy_duplicate_word_sum]
  have hφ : Continuous (effectiveLinkPhysicalTime D) := by unfold effectiveLinkPhysicalTime; fun_prop
  have hW : Continuous W := by
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    exact (effective_phase_rate_continuous D).mul
      (((hm b).comp hφ).mul ((hr a b).comp hφ))
  let X := Fin p→I
  let Y := Fin q→I
  let B := Fin k→I
  let H (x : X) (y : Y) (w : B) := ∫ z, effectiveArmOrderedConvolution (effectiveWalkStep W u x) (z.1 0) U *
        (∏ i : Fin (k+1),effectiveDuplicateWeightOnWalk W W z.1 (fun j=>z.2 j.rev)
          (effectiveWalkTarget u x) (Fin.snoc w (effectiveWalkTarget v y)) i) *
        effectiveArmOrderedConvolution (effectiveWalkStep W v y) (z.2 0) V ∂μ
  have hOne (x : X) (y : Y) (w : B) :
      f (effectiveProxyDuplicateAssemble u v x y w) =
        (offLifetimeTail (m u) t*offLifetimeTail (m v) s)*H x y w := by
    let P := effectiveProxyDuplicateAssemble u v x y w
    let ν := effectiveLabelPathLifetimes P m r
    have hL : p+(k+1)≤L := by unfold L EffectiveProxyDuplicateLength; omega
    have hR : q+(k+1)≤L := by unfold L EffectiveProxyDuplicateLength; omega
    have hx : ∀ (i : Fin (p+(k+1))) z,z∈Icc 0 U→|effectiveLinkPhaseRate D z *
        effectiveSpokeLeftStep hL ν i (effectiveLinkPhysicalTime D z)|≤1 := by
      intro i z hz
      exact hCap z ⟨hz.1,hz.2.trans (le_max_left _ _)⟩
        (P (i.castLE hL).castSucc) (P (i.castLE hL).succ)
    have hy : ∀ (i : Fin (q+(k+1))) z,z∈Icc 0 V→|effectiveLinkPhaseRate D z *
        effectiveSpokeRightStep hR ν i (effectiveLinkPhysicalTime D z)|≤1 := by
      intro i z hz
      rw [effective_proxy_label_right_step_reverse hR P m r hSym]
      exact hCap z ⟨hz.1,hz.2.trans (le_max_right _ _)⟩
        (P ((i.castLE hR).rev).succ) (P ((i.castLE hR).rev).castSucc)
    exact effective_proxy_duplicate_assembled_phase_integral u v x y w m r hSym hm hr hD hU hV ht hs hx hy
  simp_rw [hOne]
  have hMat := effective_proxy_duplicate_term_matrix W hW p k q U V u v
  change (∑ x : X,∑ y : Y,∑ w : B,
      (offLifetimeTail (m u) t*offLifetimeTail (m v) s)*H x y w)=_
  rw [←hMat]
  simp_rw [Finset.mul_sum]
  rfl

#print axioms effective_proxy_duplicate_endpoint_entry
end
end JSP960.TrueFourCycle
