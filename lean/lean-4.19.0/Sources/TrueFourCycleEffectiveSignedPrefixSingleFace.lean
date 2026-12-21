module

public import TrueFourCycleEffectiveSignedPrefixSpokeTop
public import TrueFourCycleEffectiveSignedPrefixNativePortChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_native_port_single_face_centre
    (g : Graph) (u : GraphVertex g) {h : ℝ} (hh : 0<h) (s : ℝ)
    (θ : CutEdge g→ℝ→ℝ)
    (r : effectivePhysicalSpoke g u→effectivePhysicalSpoke g u→Measure ℝ)
    (hR : ∀ x y,offLifetimeTail (r x y) (effectiveLinkPhysicalTime h s) =
      (h*Real.exp (-s))*effectiveNativeRimMatrix g u h θ s x y) :
    effectiveLinkPhaseRate h s • effectiveLifetimeCentral r (effectiveLinkPhysicalTime h s) =
      Real.exp s • effectiveNativeRimMatrix g u h θ s := by
  ext x y
  simp only [Matrix.smul_apply,smul_eq_mul,effectiveLifetimeCentral,hR,←mul_assoc,
    effective_single_rim_rate hh.ne']

theorem effective_native_certificate_integrates_single_face
    (F : ℝ→EffectiveEucEnd I) (M : Matrix I I ℝ)
    {k : ℕ} {S B P U V A : ℝ}
    (hCert : EffectiveNativeClosingCertificate F M k S B P)
    (hSym : ∀ i j,M i j=M j i) (hP : 0≤P) (hA : 0≤A)
    (hUS : U≤S) (hVS : V≤S)
    (R : ℝ→Matrix I I ℝ) (hR : Continuous R)
    (hRC : ∀ s∈Icc 0 S,(∀ j,columnAbs (R s) j≤A) ∧ ∀ i,rowAbs (R s) i≤A) :
    let K := Icc 0 (min U V)
    let H := fun s=>Real.exp s • R s
    effectiveOccupiedAbs M (effectiveEntryIntegral (volume.restrict K) (fun s=>
      effectiveArmTotal F false s U*H s*(effectiveArmTotal F false s V)ᵀ -
        effectiveArmHead F false k s U*H s*(effectiveArmHead F false k s V)ᵀ)) ≤
      (∫ s in K,B*((U-s)^k/(k.factorial:ℝ))*(A*Real.exp s*P))+
      (∫ s in K,B*((V-s)^k/(k.factorial:ℝ))*(effectiveHeadBudget 2 s U k*(A*Real.exp s))) := by
  intro K H
  have hK : IsCompact K := isCompact_Icc
  have hH : Continuous H := Real.continuous_exp.smul hR
  let d := fun s=>A*Real.exp s
  have hd : Continuous d := continuous_const.mul Real.continuous_exp
  have hCaps (s) (hs : s∈K) :
      0≤d s ∧ (∀ j,columnAbs (H s) j≤d s) ∧ ∀ i,rowAbs (H s) i≤d s := by
    have hsS : s∈Icc 0 S := ⟨hs.1,hs.2.trans ((min_le_left _ _).trans hUS)⟩
    refine ⟨by unfold d; positivity,fun j=>?_,fun i=>?_⟩
    · unfold H columnAbs d
      simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Real.exp_nonneg s),←Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left ((hRC s hsS).1 j) (Real.exp_nonneg s)).trans_eq (mul_comm _ _)
    · unfold H rowAbs d
      simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Real.exp_nonneg s),←Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left ((hRC s hsS).2 i) (Real.exp_nonneg s)).trans_eq (mul_comm _ _)
  apply effective_occupied_integrated_transposed_compact volume K hK M hCert.mask_nonnegative
    hSym F hCert.continuous_field k S B (by norm_num : (0:ℝ)≤2) hP hCert.norm_cap
    hCert.rowcol_cap hCert.closing id (fun _=>U) id (fun _=>V) d H
    continuous_id continuous_const continuous_id continuous_const hd hH
  · intro s hs
    exact ⟨hs.1,hs.2.trans (min_le_left _ _),hUS,hs.1,hs.2.trans (min_le_right _ _),hVS⟩
  · exact hCaps
  · intro s hs j
    exact (hCert.signed_flow false s V hs.1 (hs.2.trans (min_le_right _ _)) hVS).1 j

#print axioms effective_native_certificate_integrates_single_face
end
end JSP960.TrueFourCycle

