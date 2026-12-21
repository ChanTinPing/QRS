module

public import TrueFourCycleEffectiveCavityPhaseActual
public import BookPrivateCavitySameMStaticTrueDegreeGateCanonicalPredictorBridge
public import BookPrivateCavitySameMStaticTrueDegreeGateNativeLimitLaw
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterNativeLimit
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter MeasureTheory JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.PreparedCalibration
open scoped Classical Topology BigOperators ENNReal
noncomputable section

theorem effective_degree_cavity_native_all_phases {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]
    (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (e : E) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    Tendsto (fun n=>((C.privateTapeLaw n e none)
      {d | C.tapeSurvives n e none t d}).toReal) atTop
        (𝓝 ((C.degreeGateNativeTapeJet τ M e t).v 0)) := by
  letI : Fact (ENNReal.ofReal (0:ℝ)≤1) := ⟨by norm_num⟩
  obtain ⟨K,hK⟩ := degree_gate_depth_map_limit C τ (ENNReal.ofReal 0) (B:=Fintype.card T)
    (by positivity) (fun _=>by exact_mod_cast Finset.card_le_univ _)
  have h := degree_gate_analytic_mass_limit C τ (ENNReal.ofReal 0) K hK e none (⟨t,ht⟩ : ClockWindow)
  have hF (q : T) : (degreeGateParameterLimitAt M e q t).v 0=extendMap K e q t :=
    degree_gate_parameter_limit_value C τ M hM 0 (by norm_num) K hK e q t ht
  have hL : (C.degreeGateNativeTapeJet τ M e t).v 0 =
      (if τ∈C.privateOffers e none then (1-ENNReal.ofReal (0:ℝ)).toReal else 1)*
        ∏ q∈C.privateOffers e none,(1-extendMap K e q t) := by
    rw [degree_gate_native_tape_jet_value]
    simp only [hF,Catalog.privateOffers,sub_zero,ite_self,ENNReal.ofReal_zero,tsub_zero,ENNReal.toReal_one]
  rw [hL]
  refine h.congr (fun n=>?_ )
  change (C.gatedMass (degreeGateFixedTypeClock τ (ENNReal.ofReal 0)) n e none t).toReal = _
  rw [ENNReal.ofReal_zero]
  exact degree_gate_zero_native_mass_equals_private C τ n e none t ht

theorem effective_degree_cavity_call_all_phases_finite
    {Root : Type*} [Fintype Root] [DecidableEq Root] {g : Graph} {os : List Offer} {L : ℕ}
    (hw : ∀ q∈os.toFinset,Eligible g q) (e : CutEdge g) (tag : Root)
    (n : ℕ) (hn : n=0 ∨ n-1≤L) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    let C := physicalCatalog g os.toFinset hw
    (callMass (rootCall (g:=g) (os:=os) (L:=L) tag {e}) n t).toReal =
      ((C.privateTapeLaw n e none) {d | C.tapeSurvives n e none t d}).toReal := by
  intro C
  let c : Call Root g os L := rootCall tag {e}
  have hf := physical_eager_probability hw n c
    (by simp [c,supportedFocus,rootCall])
    (by simpa [c,rootCall,History.empty] using hn) t ht
  rw [physicalTapePass,show c.focus={e} by rfl,Finset.prod_singleton,show c.parent=none by rfl] at hf
  change ((Measure.pi (fun _ : Address Root g os L=>clockMeasure))
    {x | ((callScan c n t).run x).2=true}).toReal=_
  rw [hf]

#print axioms effective_degree_cavity_native_all_phases
#print axioms effective_degree_cavity_call_all_phases_finite
end
end JSP960.TrueFourCycle
