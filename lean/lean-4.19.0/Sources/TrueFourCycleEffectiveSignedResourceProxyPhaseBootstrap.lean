module

public import TrueFourCycleEffectiveSignedResourceProxyLocalBox
public import TrueFourCycleEffectiveRelativeCoreFirstExit
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory
open scoped Interval
noncomputable section

/-- Deterministic (14) first-contact closure in normalized phase. Local
ODE commitments are requested only while the complete past stays within
the clipping box. The post-contact system is never used. -/
theorem effective_proxy_phase_first_contact {I J : Type*} [Fintype I] [Fintype J]
    (z : ℝ→I→ℝ) (g : ℝ→J→ℝ) (zd : ℝ→I→ℝ) (gd : ℝ→J→ℝ) (Y : ℝ→ℝ)
    {S c e f A B ρ σ : ℝ} (hc : 0≤c) (he : 0≤e) (hf : 0≤f)
    (hA : 0≤A) (hB : 0≤B) (he₁ : e≤1) (hce : c*e≤1/4)
    (hσ : σ<ρ) (hρ : 0<ρ)
    (hz : Continuous z) (hg : Continuous g) (hY : Continuous Y) (hz0 : z 0=0) (hg0 : g 0=0)
    (hzd : ∀ i,ContinuousOn (fun u=>zd u i) (Icc 0 S))
    (hgd : ∀ j,ContinuousOn (fun u=>gd u j) (Icc 0 S))
    (hYp : ∀ u∈Icc 0 S,0≤Y u)
    (hLocal : ∀ u∈Icc 0 S,(∀ v∈Icc 0 u,max ‖z v‖ ‖g v‖≤ρ) →
      (∀ v∈Ioo 0 u,(∀ i,HasDerivAt (fun t=>z t i) (zd v i) v) ∧
        ∀ j,HasDerivAt (fun t=>g t j) (gd v j) v) ∧
      (∀ v∈Icc 0 u,(∀ i,|zd v i|≤B*Real.exp (3*v)+c*Y v+(5/2)*‖z v‖) ∧
        ∀ j,|gd v j|≤f*(‖z v‖+Y v)) ∧
      (∀ v∈Icc 0 u,Y v≤A*Real.exp (3*v)+4*‖g v‖))
    (he4 : 4*f≤e)
    (hXσ : 4*(B+2*c*A)*Real.exp (3*S)≤σ)
    (hGσ : (f/3)*(4*(B+2*c*A)+(2*A+(8*e/3)*(B+2*c*A)))*Real.exp (3*S)≤σ) :
    ∀ u∈Icc 0 S,max ‖z u‖ ‖g u‖≤σ ∧
      Y u≤(2*A+(8*e/3)*(B+2*c*A))*Real.exp (3*u) ∧
      ‖z u‖≤4*(B+2*c*A)*Real.exp (3*u) := by
  let box := fun u : ℝ=>max ‖z u‖ ‖g u‖
  have hboxC : Continuous box := hz.norm.max hg.norm
  have hbox0 : box 0<ρ := by simp [box,hz0,hg0,hρ]
  have hCut (u : ℝ) (hu : u∈Icc 0 S) (hp : ∀ v∈Icc 0 u,box v≤ρ) :
      box u≤σ ∧ Y u≤(2*A+(8*e/3)*(B+2*c*A))*Real.exp (3*u) ∧
      ‖z u‖≤4*(B+2*c*A)*Real.exp (3*u) := by
    obtain ⟨hD,hR,hCap⟩ := hLocal u hu hp
    have sub : Icc 0 u⊆Icc 0 S := fun _ hv=>⟨hv.1,hv.2.trans hu.2⟩
    have hA' := effective_proxy_local_aux_from_history g gd (fun v=>‖z v‖) Y hf
      hg.continuousOn hg0 hz.norm.continuousOn hY.continuousOn (fun _ _=>norm_nonneg _)
      (fun _ hv=>hYp _ (sub hv)) (fun j=>(hgd j).mono sub)
      (fun v hv=>(hD v hv).2) (fun v hv=>(hR v hv).2) hCap
    have hAux (t : ℝ) (ht : t∈Icc 0 u) :
        Y t≤A*Real.exp (3*t)+e*∫ v in (0:ℝ)..t,‖z v‖+Y v := by
      apply (hA' t ht).trans
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right he4 (intervalIntegral.integral_nonneg ht.1
        (fun v hv=>add_nonneg (norm_nonneg _) (hYp v (sub ⟨hv.1,hv.2.trans ht.2⟩))))
    have H := effective_proxy_local_bootstrap z g zd gd Y hu.1 hc he hf hB he₁ hce
      hz hg hY hz0 hg0 (fun i=>(hzd i).mono sub) (fun j=>(hgd j).mono sub)
      (fun _ hv=>hYp _ (sub hv)) (fun v hv=>(hD v hv).1) (fun v hv=>(hD v hv).2)
      (fun v hv=>(hR v hv).1) (fun v hv=>(hR v hv).2) hAux u ⟨hu.1,le_rfl⟩
    have hexp : Real.exp (3*u)≤Real.exp (3*S) := Real.exp_le_exp.mpr (by linarith [hu.2])
    exact ⟨max_le ((H.1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans hXσ)
      ((H.2.2.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans hGσ),H.2.1,H.1⟩
  have K := effective_core_continuous_bootstrap hσ box hboxC hbox0 (fun u hu hp=>(hCut u hu hp).1)
  intro u hu
  exact hCut u hu (fun v hv=>(K v ⟨hv.1,hv.2.trans hu.2⟩).trans hσ.le)

#print axioms effective_proxy_phase_first_contact
end
end JSP960.TrueFourCycle
