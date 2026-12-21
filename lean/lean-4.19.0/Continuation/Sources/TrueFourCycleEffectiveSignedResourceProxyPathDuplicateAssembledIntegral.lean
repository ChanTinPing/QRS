module

public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicateExteriorSteps
public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicatePhaseLocal
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Finset Set JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 6500000 in
theorem effective_proxy_duplicate_assembled_phase_integral {p k q : ℕ}
    (u v : I) (x : Fin p→I) (y : Fin q→I) (w : Fin k→I)
    (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (m i)] [∀ i j,IsProbabilityMeasure (r i j)]
    (hSym : ∀ i j,r i j=r j i)
    (hm : ∀ i,Continuous (offLifetimeTail (m i))) (hr : ∀ i j,Continuous (offLifetimeTail (r i j)))
    {D U V : ℝ} (hD : 0<D) (hU : 0≤U) (hV : 0≤V)
    (ht : effectiveLinkPhysicalTime D U≤1) (hs : effectiveLinkPhysicalTime D V≤1) :
    let L := EffectiveProxyDuplicateLength p k q
    let P := effectiveProxyDuplicateAssemble u v x y w
    let ν := effectiveLabelPathLifetimes P m r
    let hL : p+(k+1)≤L := by unfold L EffectiveProxyDuplicateLength; omega
    let hR : q+(k+1)≤L := by unfold L EffectiveProxyDuplicateLength; omega
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    let A := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
    let W := fun z a b=>effectiveLinkPhaseRate D z *
      effectiveLifetimeTransition m r (effectiveLinkPhysicalTime D z) a b
    (∀ i z,z∈Icc 0 U → |effectiveLinkPhaseRate D z *
      effectiveSpokeLeftStep hL ν i (effectiveLinkPhysicalTime D z)|≤1) →
    (∀ i z,z∈Icc 0 V → |effectiveLinkPhaseRate D z *
      effectiveSpokeRightStep hR ν i (effectiveLinkPhysicalTime D z)|≤1) →
    (A (EffectiveLeftProbeEvent (p+(k+1)) t)).toReal *
      (A (EffectiveRightProbeEvent (q+(k+1)) s)).toReal =
      (offLifetimeTail (m u) t*offLifetimeTail (m v) s) *
      ∫ z, effectiveArmOrderedConvolution (effectiveWalkStep W u x) (z.1 0) U *
        (∏ i : Fin (k+1),effectiveDuplicateWeightOnWalk W W z.1 (fun j=>z.2 j.rev)
          (effectiveWalkTarget u x) (Fin.snoc w (effectiveWalkTarget v y)) i) *
        effectiveArmOrderedConvolution (effectiveWalkStep W v y) (z.2 0) V
        ∂(effectiveOrderedPhaseMeasure (k+1) U).prod (effectiveOrderedPhaseMeasure (k+1) V) := by
  intro L P ν hL hR t s A W hWL hWR
  let d := effectiveLinkPhaseRate D
  let φ := effectiveLinkPhysicalTime D
  let WL := fun i z=>d z*effectiveSpokeLeftStep hL ν i (φ z)
  let WR := fun i z=>d z*effectiveSpokeRightStep hR ν i (φ z)
  have hν (key : EffectivePathLifeKey L) : Continuous (offLifetimeTail (ν key)) := by
    rcases key with j|j
    · exact hm (P j)
    · exact hr (P j.castSucc) (P j.succ)
  have hφ : Continuous φ := by unfold φ effectiveLinkPhysicalTime; fun_prop
  have hML (i) : Measurable (WL i) := by
    unfold WL effectiveSpokeLeftStep
    exact ((effective_phase_rate_continuous D).mul (((hν _).mul (hν _)).comp hφ)).measurable
  have hMR (i) : Measurable (WR i) := by
    unfold WR effectiveSpokeRightStep
    exact ((effective_phase_rate_continuous D).mul (((hν _).mul (hν _)).comp hφ)).measurable
  rw [effective_proxy_duplicate_independent_phase_arms hL hR ν hν hD hU hV ht hs]
  have hl₀ : P 0=u := (effectiveProxyDuplicateWordEquiv p k q u v (x,y,w)).2.1
  have hr₀ : P (Fin.last L)=v := (effectiveProxyDuplicateWordEquiv p k q u v (x,y,w)).2.2
  change (offLifetimeTail (m (P 0)) t*offLifetimeTail (m (P (Fin.last L))) s) *
      (effectiveArmOrderedConvolution WL 0 U*effectiveArmOrderedConvolution WR 0 V)=_
  rw [hl₀,hr₀,effective_proxy_duplicate_phase_disintegrate_local WL hML hU hWL,
    effective_proxy_duplicate_phase_disintegrate_local WR hMR hV hWR,←integral_prod_mul]
  refine congrArg (fun z=>(offLifetimeTail (m u) t*offLifetimeTail (m v) s)*z) ?_
  apply integral_congr_ae
  filter_upwards [] with z
  obtain ⟨hXL,hYR⟩ := effective_proxy_duplicate_exterior_phase_steps u v x y w m r hSym D
  have hX : (fun (i : Fin p) s=>WL (Fin.castAdd (k+1) i) s)=effectiveWalkStep W u x := by
    funext i s
    exact hXL i s
  have hY : (fun (i : Fin q) s=>WR (Fin.castAdd (k+1) i) s)=effectiveWalkStep W v y := by
    funext i s
    exact hYR i s
  rw [hX,hY]
  have hRef :
      (∏ j : Fin (k+1),WR (Fin.natAdd q j) (z.2 j))=
      ∏ j : Fin (k+1),WR (Fin.natAdd q j.rev) (z.2 j.rev) := by
    exact (Equiv.prod_comp (Fin.revPerm (n:=k+1)) (fun j=>WR (Fin.natAdd q j) (z.2 j))).symm
  rw [hRef]
  have hMid :
      (∏ j : Fin (k+1),WL (Fin.natAdd p j) (z.1 j))*
        (∏ j : Fin (k+1),WR (Fin.natAdd q j.rev) (z.2 j.rev)) =
      ∏ i : Fin (k+1),effectiveDuplicateWeightOnWalk W W z.1 (fun j=>z.2 j.rev)
        (effectiveWalkTarget u x) (Fin.snoc w (effectiveWalkTarget v y)) i := by
    rw [←Finset.prod_mul_distrib]
    have H := effective_proxy_duplicate_middle_word_exact P m r hSym D z.1 z.2
    dsimp only at H
    have hStart : effectiveProxyDuplicateMiddleStart P=effectiveWalkTarget u x :=
      effective_proxy_duplicate_assembled_start u v x y w
    have hWord : effectiveProxyDuplicateMiddleWord P=Fin.snoc w (effectiveWalkTarget v y) :=
      effective_proxy_duplicate_assembled_middle u v x y w
    rw [hStart,hWord] at H
    exact H
  rw [←hMid]
  ring

#print axioms effective_proxy_duplicate_assembled_phase_integral
end
end JSP960.TrueFourCycle
