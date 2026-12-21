module

public import TrueFourCycleEffectiveRelativeCoreVectorEnvelope
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators Topology
noncomputable section
variable {E T : Type*} [DecidableEq T] [Fintype E] [Fintype T]

set_option maxHeartbeats 1900000 in
theorem effective_core_vector_parent_bound (C D : Catalog (E:=E) (T:=T)) (J J' : E→T→ℝ→ℝ)
    (hJ : ∀ e a,Continuous (J e a)) (hJ' : ∀ e a,Continuous (J' e a))
    (hc : C.pairedOnUnit J) (hd : D.pairedOnUnit J') {h S R U x y : ℝ}
    (hh : 0<h) (hUS : U∈Set.Icc 0 S) (hSR : S≤R)
    (hx : 0≤x) (hy : 0≤y) (hxB : x≤1/8) (hyB : y≤1/8)
    (hSub : ∀ e,D.offers e⊆C.offers e)
    (hL : ∀ e a,a∈D.offers e → D.left e a=C.left e a)
    (hR : ∀ e a,a∈D.offers e → D.right e a=C.right e a)
    (hT : ∀ s∈Set.Icc 0 S,effectiveLinkPhysicalTime h s∈Set.Icc 0 1)
    (hOld : ∀ s∈Set.Icc 0 S,∀ e a,
      let t := effectiveLinkPhysicalTime h s
      effectiveRowPresentHit C J e a t≤1/4 ∧ C.survive J e t≠0 ∧ C.omit J e a t≠0 ∧
      |C.omit J e a t|≤4*Real.exp (-s) ∧ (a∈C.offers e → |J e a t|≤8*R/h))
    (hNew : ∀ s∈Set.Icc 0 S,∀ e a,effectiveRowPresentHit D J' e a (effectiveLinkPhysicalTime h s)<1)
    (hZ : ∀ s∈Set.Icc 0 U,‖effectiveCoreVectorZ C D J J' h S s‖≤x)
    (hY : ∀ s∈Set.Icc 0 U,‖effectiveCoreVectorY C D J J' h S s-(fun a=>effectiveCoreVectorZ C D J J' h S s a.1)‖≤y) :
    ‖effectiveCoreVectorY C D J J' h S U-(fun a=>effectiveCoreVectorZ C D J J' h S U a.1)‖≤
      (192*R/h)*(1+x+y) := by
  have hR₀ : 0≤R := hUS.1.trans (hUS.2.trans hSR)
  have hIncl (s : ℝ) (hs : s∈Set.Icc 0 U) : s∈Set.Icc 0 S :=
    ⟨hs.1,hs.2.trans hUS.2⟩
  have hz₀ (s : ℝ) (hs : s∈Set.Icc 0 U) (e : E) :
      |effectiveCoreRootRatio C D J J' e (effectiveLinkPhysicalTime h s)|≤x := by
    simpa only [Real.norm_eq_abs,effectiveCoreVectorZ,effectiveCoreClampedTime,
      effective_core_window_clamp_eq (hIncl s hs)] using
      (norm_le_pi_norm (effectiveCoreVectorZ C D J J' h S s) e).trans (hZ s hs)
  have hy₀ (s : ℝ) (hs : s∈Set.Icc 0 U) (e : E) (a : T) :
      |effectiveCoreOmittedRatio C D J J' e a (effectiveLinkPhysicalTime h s)-
        effectiveCoreRootRatio C D J J' e (effectiveLinkPhysicalTime h s)|≤y := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,effectiveCoreVectorZ,effectiveCoreVectorY,
      effectiveCoreClampedTime,effective_core_window_clamp_eq (hIncl s hs)] using
      (norm_le_pi_norm (effectiveCoreVectorY C D J J' h S s-
        (fun b : E×T=>effectiveCoreVectorZ C D J J' h S s b.1)) (e,a)).trans (hY s hs)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  rintro ⟨e,a⟩
  simp only [Pi.sub_apply,Real.norm_eq_abs,effectiveCoreVectorZ,effectiveCoreVectorY,
    effectiveCoreClampedTime,effective_core_window_clamp_eq hUS]
  let u := effectiveLinkPhysicalTime h U
  have huU : U∈Set.Icc 0 U := ⟨hUS.1,le_rfl⟩
  obtain ⟨hOldA,hM,_,_,hGone⟩ := hOld U hUS e a
  apply effective_core_parent_envelope C D J J' e a hh hR₀ hx hy (hSub e)
    hM hOldA (hNew U hUS e a) hxB (hz₀ U huU e) ((hy₀ U huU e a).trans hyB)
    ⟨hUS.1,hUS.2.trans hSR⟩ hGone
  intro ha
  exact effective_core_kept_parent_hit C D J J' hJ hJ' hc hd e a hh hUS.1 hx hy
    (by linarith only [hxB,hyB]) (hT U hUS) (hL e a ha) (hR e a ha) (fun f _ s hs=>
      let H := hOld s (hIncl s hs) f a
      ⟨H.2.2.1,H.2.2.2.1,hz₀ s hs f,hy₀ s hs f a⟩)

#print axioms effective_core_vector_parent_bound
end
end JSP960.TrueFourCycle
