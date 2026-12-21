module

public import TrueFourCycleEffectiveRelativeCoreFlowContinuous
public import TrueFourCycleEffectiveRelativeCoreVectorParent
public import TrueFourCycleEffectiveRelativeCoreNumbers
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators Topology
noncomputable section
variable {E T : Type*} [DecidableEq T] [Fintype E] [Fintype T]

set_option maxHeartbeats 2700000 in
theorem effective_core_directed_flow (C D : Catalog (E:=E) (T:=T)) (J J' : E→T→ℝ→ℝ)
    (hJ : ∀ e a,Continuous (J e a)) (hJ' : ∀ e a,Continuous (J' e a))
    (hc : C.pairedOnUnit J) (hd : D.pairedOnUnit J')
    (A : (E→ℝ)→L[ℝ](E→ℝ)) {h S R X j δ : ℝ}
    (hh : 0<h) (hS : 0≤S) (hSR : S≤R) (hRX : R≤X) (hx : 1≤X)
    (hj : 0≤j) (hjX : j≤X) (hδ : 0≤δ)
    (hTiny : X^5/h≤1/10^12) (hWeight : X^2*δ≤1/1000)
    (hOp : ∀ s∈Set.Icc 0 R,‖NormedSpace.exp ℝ (s • A)‖≤X)
    (hSub : ∀ e,D.offers e⊆C.offers e)
    (hL : ∀ e a,a∈D.offers e → D.left e a=C.left e a)
    (hR : ∀ e a,a∈D.offers e → D.right e a=C.right e a)
    (hRow : ∀ e,((C.offers e).card:ℝ)≤2*h)
    (hDel : ∀ e,(((C.offers e)\(D.offers e)).card:ℝ)≤j)
    (hA : ∀ z e,(A z) e= -∑ a∈C.offers e,h⁻¹*(z (C.left e a)+z (C.right e a)))
    (hTi : ∀ s∈Set.Ioo 0 S,effectiveLinkPhysicalTime h s∈Set.Ioo 0 1)
    (hT : ∀ s∈Set.Icc 0 S,effectiveLinkPhysicalTime h s∈Set.Icc 0 1)
    (hOld : ∀ s∈Set.Icc 0 S,∀ e a,
      let t := effectiveLinkPhysicalTime h s
      effectiveRowPresentHit C J e a t≤1/4 ∧ C.survive J e t≠0 ∧ C.omit J e a t≠0 ∧
      |C.omit J e a t|≤4*Real.exp (-s) ∧ (a∈C.offers e → |J e a t|≤8*R/h))
    (hM : ∀ s∈Set.Icc 0 S,∀ e,C.survive J e (effectiveLinkPhysicalTime h s)≠0)
    (hNew : ∀ s∈Set.Icc 0 S,∀ e a,effectiveRowPresentHit D J' e a (effectiveLinkPhysicalTime h s)<1)
    (hw : ∀ s∈Set.Icc 0 S,∀ e a,a∈C.offers e →
      let w := effectiveCoreVectorWeight C J h S s e a
      0≤w ∧ w≤2/h ∧ |w-h⁻¹|≤δ/h) :
    ∀ s∈Set.Icc 0 S, ∀ e,
      let t := effectiveLinkPhysicalTime h s
      |effectiveCoreRootRatio C D J J' e t|≤61480*X^3/h ∧
      ∀ a,|effectiveCoreOmittedRatio C D J J' e a t-effectiveCoreRootRatio C D J J' e t|≤768*R/h := by
  let z := effectiveCoreVectorZ C D J J' h S
  let u := effectiveCoreVectorY C D J J' h S
  let y := fun s=>‖u s-(fun a=>z s a.1)‖
  let F := fun s=>effectiveCoreVectorDrift C D J J' h S s-A (z s)
  let B := 192*R/h
  let G := j/h
  let H := j/h+δ
  let τ := 1/(10000*X^2)
  have hR₀ := hS.trans hSR
  have hO (s : ℝ) (hs : s∈Set.Icc 0 S) (e : E) (a : T) :=
    (hOld s hs e a).2.2.1
  obtain ⟨hz,_,hy⟩ := effective_core_clamped_ratios_continuous C D J J' hJ hJ' hS hM hO
  obtain ⟨hz0,hy0⟩ := effective_core_clamped_initial C D J J' hc hd (h:=h) hS
  have hF : Continuous F :=
    (effective_core_vector_drift_continuous C D J J' hJ hJ' hS hM hO).sub (A.continuous.comp hz)
  obtain ⟨hτ,hτB,hB,_,hAbs,hGate,hBound⟩ :=
    effective_core_polynomial_absorption hx hh hR₀ hRX hj hjX hδ hTiny hWeight
  have hP : 0≤X := zero_le_one.trans hx
  have hA₀ : 0≤j/h+δ+2*τ := by positivity
  have hAbs' : (X*S*20)*(H+2*τ)≤1/2 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSR hP) (by norm_num)) hA₀).trans hAbs
  have hMon : 2*(X*S*20)*(G+8*B)≤2*(X*R*20)*(G+8*B) := by
    gcongr
  have hGate' : max (4*B) (2*(X*S*20)*(G+8*B))<τ :=
    (max_le_max le_rfl hMon).trans_lt hGate
  have hMain := effective_core_fixed_relative_bootstrap_bounded_sup A z F y hS hP
    (by norm_num : (0:ℝ)≤20) (show 0≤B by positivity) (show 0≤G by positivity) (show 0≤H by positivity)
    hB hτ (hτB.trans (by norm_num)) hAbs' hGate' hz0 hy0 hz hy (fun _ _=>norm_nonneg _)
    (fun s hs=>hOp s ⟨hs.1,hs.2.trans hSR⟩) ?_ ?_
  · intro s hs e
    obtain ⟨hm,hn⟩ := hMain s hs
    have hZ := (norm_le_pi_norm (z s) e).trans (hm.trans (hMon.trans hBound))
    have hY (a : T) := (norm_le_pi_norm (u s-fun b : E×T=>z s b.1) (e,a)).trans hn
    refine ⟨?_,fun a=>?_⟩
    · simpa only [z,effectiveCoreVectorZ,effectiveCoreClampedTime,effective_core_window_clamp_eq hs,
        Real.norm_eq_abs] using hZ
    · simpa only [u,z,effectiveCoreVectorY,effectiveCoreVectorZ,effectiveCoreClampedTime,
        effective_core_window_clamp_eq hs,Pi.sub_apply,Real.norm_eq_abs,
        show 4*B=768*R/h by unfold B;ring] using hY a
  · intro t ht _
    refine ⟨hF.continuousOn,fun s hs=>?_⟩
    have hss : s∈Set.Ioo 0 S := ⟨hs.1,hs.2.trans_le ht.2⟩
    have hsc : s∈Set.Icc 0 S := ⟨hss.1.le,hss.2.le⟩
    rw [show A (z s)+F s=effectiveCoreVectorDrift C D J J' h S s by unfold F; abel]
    exact effective_core_vector_drift_actual C D J J' hJ hJ' hc hd hh hss
      (hTi s hss) (hM s hsc) (hO s hsc) hSub hL hR
  · intro t ht _ x y' hx' hxB hy' hyB hSup
    constructor
    · intro s hs
      exact effective_core_vector_drift_bound C D J J' A hh hj hδ hx' hy'
        (by nlinarith only [hxB,hyB,hτB]) hSub hRow hDel hA
        (hw s ⟨hs.1,hs.2.trans ht.2⟩) (hSup s hs).1 (hSup s hs).2
    · intro s hs
      have hsc : s∈Set.Icc 0 S := ⟨hs.1,hs.2.trans ht.2⟩
      have hi (q : ℝ) (hq : q∈Set.Icc 0 s) : q∈Set.Icc 0 t := ⟨hq.1,hq.2.trans hs.2⟩
      exact effective_core_vector_parent_bound C D J J' hJ hJ' hc hd hh hsc hSR hx' hy'
        (hxB.trans hτB) (hyB.trans hτB) hSub hL hR hT hOld hNew
        (fun q hq=>(hSup q (hi q hq)).1) (fun q hq=>(hSup q (hi q hq)).2)

#print axioms effective_core_directed_flow
end
end JSP960.TrueFourCycle
