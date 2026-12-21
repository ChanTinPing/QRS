module

public import TrueFourCycleEffectiveSignedPrefixLocalField
public import TrueFourCycleEffectiveSignedResourceProxyPathPositiveJointWalk
public import TrueFourCycleEffectiveSharedSpokePhaseSigned
public import TrueFourCycleAdjacentOpenPhysicalClip
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Finset Set
open scoped BigOperators Interval Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 6500000 in
/-- Exact actual clock area to phase area for the *positive error*
carrier. This retains both physical clocks and has no common
survival deficit. The signed main term has a separate chart. -/
theorem effective_proxy_joint_spoke_positive_phase_term
    (p q : ℕ) (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (m i)] [∀ i j,IsProbabilityMeasure (r i j)]
    (hSym : ∀ i j,r i j=r j i)
    (hM : ∀ i,Continuous (offLifetimeTail (m i)))
    (hR : ∀ i j,Continuous (offLifetimeTail (r i j)))
    (u v : I) {D S U V : ℝ} (hD : 0<D)
    (hU : U∈Icc 0 S) (hV : V∈Icc 0 S)
    (hPhys : ∀ z∈Icc 0 S,effectiveLinkPhysicalTime D z∈Icc (0:ℝ) 1)
    (W : ℝ→EffectiveEucEnd I) (H : ℝ×ℝ→Matrix I I ℝ)
    (hW : ∀ z∈Icc 0 S,effectiveLinkPhaseRate D z •
      effectiveMatrixCLM (I:=I)
        (effectiveLifetimeTransition m r (effectivePhysicalClockClip (effectiveLinkPhysicalTime D z)))=W z)
    (hH : ∀ x∈Icc 0 S,∀ y∈Icc 0 S,
      (effectiveLinkPhaseRate D x*effectiveLinkPhaseRate D y) •
        effectiveProxyJointPhysicalSpokeMatrix m r
          (effectivePhysicalClockClip (effectiveLinkPhysicalTime D x))
          (effectivePhysicalClockClip (effectiveLinkPhysicalTime D y))=H (x,y)) :
    let L := EffectiveSpokePathLength p q
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    (∑ b : Fin q→I,∑ a : Fin p→I,∑ z : I,∫ marks,
      effectiveJointMarkWeight
        (effectiveLabelPathLifetimes (effectiveSpokeAssemble u v z a b) m r)
          (p+1) (q+1) t s marks ∂Measure.pi (fun _ : Fin L=>effectiveClock)) =
    (offLifetimeTail (m u) t*offLifetimeTail (m v) s) *
      ∫ x in (0:ℝ)..U,∫ y in (0:ℝ)..V,
        (effectiveOperatorMatrix (orderedLinkDyson false x (fun w=>-W w) (fun _=>1) p U) *
          H (x,y) *
          (effectiveOperatorMatrix (orderedLinkDyson false y (fun w=>-W w) (fun _=>1) q V))ᵀ) u v := by
  intro L t s
  let clip := effectivePhysicalClockClip
  let φ := effectiveLinkPhysicalTime D
  let F := fun z=> -(effectiveMatrixCLM (I:=I) (effectiveLifetimeTransition m r (clip z)))
  let C := fun z : ℝ×ℝ=>effectiveProxyJointPhysicalSpokeMatrix m r (clip z.1) (clip z.2)
  have hc : Continuous clip := effective_physical_clock_clip_continuous
  have hMat : Continuous (fun z=>effectiveLifetimeTransition m r (clip z)) :=
    continuous_pi (fun i=>continuous_pi (fun j=>((hM j).comp hc).mul ((hR i j).comp hc)))
  have hF : Continuous F := (effective_matrix_clm_continuous.comp hMat).neg
  have hRMat : Continuous (fun z=>effectiveLifetimeCentral r (clip z)) :=
    continuous_pi (fun i=>continuous_pi (fun j=>(hR i j).comp hc))
  have hTr : Continuous (fun A : Matrix I I ℝ=>Aᵀ) :=
    continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
  have hDiag : Continuous (fun z : ℝ×ℝ=>diagonal
      (fun i=>offLifetimeTail (m i) (max (clip z.1) (clip z.2)))) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hij : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact (hM i).comp ((hc.comp continuous_fst).max (hc.comp continuous_snd))
    · simpa only [Matrix.diagonal_apply_ne _ hij] using
        (continuous_const : Continuous (fun _ : ℝ×ℝ=>(0:ℝ)))
  have hC : Continuous C :=
    ((hRMat.comp continuous_fst).mul hDiag).mul (hTr.comp (hRMat.comp continuous_snd))
  let f := fun z : ℝ×ℝ=>
    (effectiveOperatorMatrix (orderedLinkDyson false z.1 F (fun _=>1) p t) *
      C z*(effectiveOperatorMatrix (orderedLinkDyson false z.2 F (fun _=>1) q s))ᵀ) u v
  have hL : Continuous (fun z : ℝ×ℝ=>effectiveOperatorMatrix
        (orderedLinkDyson false z.1 F (fun _=>1) p t)) :=
    effective_operator_matrix_continuous.comp
      ((effective_ordered_dyson_joint_continuous false F _ hF continuous_const p).comp
        (continuous_fst.prodMk continuous_const))
  have hR' : Continuous (fun z : ℝ×ℝ=>effectiveOperatorMatrix
        (orderedLinkDyson false z.2 F (fun _=>1) q s)) :=
    effective_operator_matrix_continuous.comp
      ((effective_ordered_dyson_joint_continuous false F _ hF continuous_const q).comp
        (continuous_snd.prodMk continuous_const))
  have hf : Continuous f := (continuous_apply v).comp ((continuous_apply u).comp
    ((hL.mul hC).mul (hTr.comp hR')))
  rw [effective_proxy_joint_spoke_fixed_length_positive p q m r hSym
    (fun j=>(hM j).continuousOn) (fun j k=>(hR j k).continuousOn)
    u v t s (hPhys U hU).2 (hPhys V hV).2]
  change _*(∫ z : ℝ×ℝ,if z.1<t ∧ z.2<s then f z else 0 ∂effectiveClock.prod effectiveClock)=_
  rw [adjacent_open_two_clocks_exact_rectangle (hPhys U hU) (hPhys V hV) f hf]
  unfold f
  rw [effective_two_time_signed_term_phase false false F F C hF hF hC p q u v (A:=U) (B:=V) hD hV.1]
  refine congrArg (fun val=>(offLifetimeTail (m u) t*offLifetimeTail (m v) s)*val) ?_
  apply intervalIntegral.integral_congr
  intro x hx
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hU.1] at hx
  rw [uIcc_of_le hV.1] at hy
  let E := fun a=>effectiveLinkPhaseRate D a • F (effectiveLinkPhysicalTime D a)
  have hNeg (a : ℝ) (ha : a∈Icc 0 S) : E a= -W a := by
    unfold E F
    rw [smul_neg,hW a ha]
  have hX := effective_dyson_local_field_congr false E (fun a=>-W a)
    (fun _=>1) (fun _=>1) x U hx.2
    (fun a ha=>hNeg a ⟨hx.1.trans ha.1,ha.2.trans hU.2⟩) (fun _ _=>rfl) p
  have hY := effective_dyson_local_field_congr false E (fun a=>-W a)
    (fun _=>1) (fun _=>1) y V hy.2
    (fun a ha=>hNeg a ⟨hy.1.trans ha.1,ha.2.trans hV.2⟩) (fun _ _=>rfl) q
  change (effectiveOperatorMatrix (orderedLinkDyson false x E (fun _=>1) p U) *
      ((effectiveLinkPhaseRate D x*effectiveLinkPhaseRate D y)•C (φ x,φ y)) *
      (effectiveOperatorMatrix (orderedLinkDyson false y E (fun _=>1) q V))ᵀ) u v=_
  rw [hX,hY]
  exact congrArg (fun A=> (effectiveOperatorMatrix (orderedLinkDyson false x (fun a=>-W a) (fun _=>1) p U)
      *A*(effectiveOperatorMatrix (orderedLinkDyson false y (fun a=>-W a) (fun _=>1) q V))ᵀ) u v)
    (hH x ⟨hx.1,hx.2.trans hU.2⟩ y ⟨hy.1,hy.2.trans hV.2⟩)

#print axioms effective_proxy_joint_spoke_positive_phase_term
end
end JSP960.TrueFourCycle
