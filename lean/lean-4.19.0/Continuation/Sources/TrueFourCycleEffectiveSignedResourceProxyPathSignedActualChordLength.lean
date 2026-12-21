module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedChordPhysicalFold
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSelectedPhysicalWord
public import TrueFourCycleEffectiveSignedResourceProxyPathActualChordMean
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival.Timeline
open Set Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

/-- A selected signed sector's simple extra-chord error obeys the
exact graph-only envelope used by the stopped true chord gate. In
particular the dependent two-arm selector does not create a further
factor equal to the number of arms or slots. -/
theorem effective_proxy_signed_actual_chord_length
    {g : Graph} {D U κ : ℝ} (hD : 1≤D) (hU : U∈Icc 0 (degreeGateNormHorizon D))
    (hκ : 1≤κ) (hκ₂ : κ≤2) (N k : ℕ) (hDeq : D=lowerCommonD N)
    (hκL : κ^(2*(k+2)+1:ℕ)≤2)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hVert : ∀ e∈g.toFinset,e.2<N)
    (A : Finset (Fin (k+3))) (B : Finset (Fin (k+2))) :
    let L := k+2
    let μ := fun _ : Fin L=>clockMeasure
    let t := effectiveLinkPhysicalTime D U
    let F (u : GraphVertex g) (w : Fin (L+1)→effectivePhysicalSpoke g u) :=
      let ν := effectiveLabelPathLifetimes w (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)
      (∑ i∈A,effectiveProxySignedSpokePiece μ ν t t i)+
        (∑ j∈B,effectiveProxySignedFacePiece μ ν t t j)
    let I (u : GraphVertex g) := effectivePhysicalSpoke g u
    (∑ u : GraphVertex g,∑ x : I u,∑ y : I u,(D*effectivePhysicalLink g u D y x)*
      (∑ w : {w : Fin (L+1)→I u // w 0=x ∧ w (Fin.last L)=y},
        if Function.Injective w.val ∧ ¬effectiveProxyWordInduced u hSort w.val then |F u w.val| else 0))≤
      effectiveProxyActualChordEnvelope N k g := by
  classical
  intro L μ t F I
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  have ht := effective_proxy_phase_in_closed_unit hD₀ hU
  let E := (8*(1+2*D)^129)*(D⁻¹)^L
  have hE : 0≤E := by unfold E;positivity
  have hF (u : GraphVertex g) (w : Fin (L+1)→I u) : |F u w|≤E := by
    let ν := effectiveLabelPathLifetimes w (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)
    have hA : |F u w|≤effectiveProxyPositiveMainBill μ ν t t := by
      unfold F effectiveProxySignedSpokePiece effectiveProxySignedFacePiece
      simp only [←mul_sum]
      exact effective_proxy_short_signed_selected_sector_bill μ ν t t A B
    have hI : 0≤effectiveProxyIndepOverlapBill μ ν t t := by
      unfold effectiveProxyIndepOverlapBill
      dsimp only
      exact sum_nonneg fun i _=>sum_nonneg fun j _=>by split <;> positivity
    have hNu := effective_proxy_full_rim_path_calibrated u hD₀ hκ law hQ w
    have hN (e : EffectivePathLifeKey L) (z : ℝ) (hz : z∈Icc (0:ℝ) 1) :
        offLifetimeTail (ν e) z≤2*effectiveProxySafeProfile D z := by
      apply (hNu e z hz).trans
      have hPos : 0≤effectiveProxySafeProfile D z := by
        obtain ⟨v,hv,rfl⟩:=effective_proxy_phase_surj hD₀ hz
        rw [effective_proxy_safe_profile_phase hD₀ hv.1]
        positivity
      exact mul_le_mul_of_nonneg_right hκ₂ hPos
    exact hA.trans ((le_add_of_nonneg_right hI).trans
      (effective_proxy_uniform_positive_word_amplitude hD₀ ν ht ht hN))
  have hZero (u : GraphVertex g) (w : Fin (L+1)→I u)
      (hM : ∃ j : Fin L,effectivePhysicalLink g u D (w j.castSucc) (w j.succ)=0) :
      F u w=0 :=
    (effective_proxy_signed_selected_physical_word u hD hU hκ (by omega)
      hκL law hQ w A B).2.2 hM
  have H := effective_proxy_signed_chord_physical_fold hD₀ N k hSort hVert F hE hF hZero
  simpa only [E,L,effectiveProxyActualChordEnvelope,hDeq,div_eq_mul_inv,inv_pow] using H

#print axioms effective_proxy_signed_actual_chord_length
end
end JSP960.TrueFourCycle
