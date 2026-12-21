module

public import TrueFourCycleEffectiveSignedPrefixSpokeCertificate
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1800000 in
theorem effective_native_certificate_integrates_spoke
    (F : ℝ→EffectiveEucEnd I) (M : Matrix I I ℝ)
    {k : ℕ} {S B P U V : ℝ}
    (hCert : EffectiveNativeClosingCertificate F M k S B P)
    (hSym : ∀ i j,M i j=M j i) (hP : 0≤P)
    (hUS : U≤S) (hVS : V≤S)
    (H : ℝ×ℝ→Matrix I I ℝ) (hH : Continuous H)
    (hHC : ∀ z∈Icc 0 S ×ˢ Icc 0 S,
      (∀ j,columnAbs (H z) j≤32*Real.exp (min z.1 z.2)) ∧
      ∀ i,rowAbs (H z) i≤32*Real.exp (min z.1 z.2)) :
    let K := Icc 0 U ×ˢ Icc 0 V
    let d := fun z : ℝ×ℝ=>32*Real.exp (min z.1 z.2)
    effectiveOccupiedAbs M (effectiveEntryIntegral (volume.restrict K) (fun z=>
      effectiveArmTotal F false z.1 U*H z*(effectiveArmTotal F false z.2 V)ᵀ -
        effectiveArmHead F false k z.1 U*H z*(effectiveArmHead F false k z.2 V)ᵀ)) ≤
      (∫ z in K,B*((U-z.1)^k/(k.factorial:ℝ))*(d z*P))+
      (∫ z in K,B*((V-z.2)^k/(k.factorial:ℝ))*(effectiveHeadBudget 2 z.1 U k*d z)) := by
  intro K d
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hd : Continuous d := continuous_const.mul
    (Real.continuous_exp.comp (continuous_fst.min continuous_snd))
  apply effective_occupied_integrated_transposed_compact volume K hK M hCert.mask_nonnegative
    hSym F hCert.continuous_field k S B (by norm_num : (0:ℝ)≤2) hP hCert.norm_cap
    hCert.rowcol_cap hCert.closing Prod.fst (fun _=>U) Prod.snd (fun _=>V) d H
    continuous_fst continuous_const continuous_snd continuous_const hd hH
  · intro z hz
    exact ⟨hz.1.1,hz.1.2,hUS,hz.2.1,hz.2.2,hVS⟩
  · intro z hz
    exact ⟨by dsimp [d]; positivity,
      hHC z ⟨⟨hz.1.1,hz.1.2.trans hUS⟩,⟨hz.2.1,hz.2.2.trans hVS⟩⟩⟩
  · intro z hz j
    exact (hCert.signed_flow false z.2 V hz.2.1 hz.2.2 hVS).1 j

#print axioms effective_native_certificate_integrates_spoke
end
end JSP960.TrueFourCycle

