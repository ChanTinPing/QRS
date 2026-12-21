module

public import TrueFourCycleEffectiveCavityPhaseSemantics
public import BookPrivateCavitySameMStaticTrueDegreeGateCanonicalPredictorTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter MeasureTheory JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.PreparedCalibration
open scoped Classical Topology BigOperators ENNReal
noncomputable section

theorem effective_degree_cavity_call_all_phases_tail
    {Root : Type*} [Fintype Root] [DecidableEq Root] {g : Graph} {os : List Offer} {L : ℕ}
    (hw : ∀ q∈os.toFinset,Eligible g q) (e : CutEdge g) (tag : Root)
    (n : ℕ) (hn : n=0 ∨ n-1≤L) (t : ℝ) (ht : t∈Icc (0:ℝ) 1)
    (B : ℝ) (hB : 0≤B) :
    let C := physicalCatalog g os.toFinset hw
    ∀ (τ : CutFace os.toFinset) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace os.toFinset))),
    Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) →
    (∀ i,((C.offers i).card:ℝ)≤B) →
    |(callMass (rootCall (g:=g) (os:=os) (L:=L) tag {e}) n t).toReal-
      (C.degreeGateNativeTapeJet τ M e t).v 0| ≤
      ((C.offers e).card:ℝ)*((2*B)^n*t^(n+1)/(Nat.factorial (n+1):ℝ)) := by
  intro C τ M hM hRows
  obtain ⟨P,hP,hV,_,_⟩ := exists_continuous_pairedOnUnit C hB hRows
  have hT := tape_survival_tendsto_cavity C P hP e none t ht
  change Tendsto (fun n=>(C.privateTapeLaw n e none) {x | C.tapeSurvives n e none t x}) atTop
    (𝓝 (ENNReal.ofReal (C.survive (extendMap P) e t))) at hT
  have hC := (ENNReal.continuousAt_toReal (ENNReal.ofReal_ne_top :
    ENNReal.ofReal (C.survive (extendMap P) e t)≠⊤)).tendsto.comp hT
  have hPos : 0≤C.survive (extendMap P) e t :=
    prod_nonneg fun q _=>sub_nonneg.mpr ((limitHit_bounds C P hP ⟨t,ht⟩ e q).2.trans ht.2)
  have hM' := effective_degree_cavity_native_all_phases C τ M hM e t ht
  have hEq : (C.degreeGateNativeTapeJet τ M e t).v 0=C.survive (extendMap P) e t :=
    tendsto_nhds_unique hM' (by simpa [Function.comp_def,ENNReal.toReal_ofReal hPos] using hC)
  rw [hEq,effective_degree_cavity_call_all_phases_finite hw e tag n hn t ht,abs_sub_comm]
  have hTail := private_tape_truncation_error C P hP hV hB hRows n e ht
  simpa only [mul_assoc,mul_div_assoc,mul_left_comm,mul_comm] using hTail

#print axioms effective_degree_cavity_call_all_phases_tail
end
end JSP960.TrueFourCycle
