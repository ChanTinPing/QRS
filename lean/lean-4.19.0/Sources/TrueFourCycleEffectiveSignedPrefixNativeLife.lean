module

public import TrueFourCycleEffectiveSignedPrefixCertificate
public import TrueFourCycleEffectiveSignedPrefixSpokeCentre
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open scoped Classical BigOperators Topology ENNReal
noncomputable section

theorem effective_degree_cavity_native_mass_unit {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]
    (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (e : E) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    (C.degreeGateNativeTapeJet τ M e t).v 0 ∈ Icc (0:ℝ) 1 := by
  apply isClosed_Icc.mem_of_tendsto (effective_degree_cavity_native_all_phases C τ M hM e t ht)
  refine Filter.Eventually.of_forall fun n=>⟨ENNReal.toReal_nonneg,?_⟩
  exact (ENNReal.toReal_mono (by simp) (prob_le_one :
    (C.privateTapeLaw n e none) {d | C.tapeSurvives n e none t d}≤1)).trans_eq ENNReal.toReal_one

theorem effective_log_phase_is_physical {h s : ℝ} (hh : 0<h)
    (hs : s∈Icc 0 (degreeGateNormHorizon h)) : degreeGateTime h s∈Icc (0:ℝ) 1 := by
  unfold degreeGateTime degreeGateNormHorizon at *
  constructor
  · exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith [hs.1]))) (by positivity)
  · apply (div_le_iff₀ (by positivity)).mpr
    have h1 : 0<1+2*h := by positivity
    have h2 : Real.exp (2*s)≤1+2*h := by
      rw [←Real.exp_log h1]
      exact Real.exp_le_exp.mpr (by linarith [hs.2])
    linarith

theorem effective_native_survival_phase_model {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]
    (C : Catalog (E:=E) (T:=T)) (τ : T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    {h : ℝ} (hh : 0<h) {s : ℝ} (hs : s∈Icc 0 (degreeGateNormHorizon h)) (e : E) :
    Real.exp (-s)*effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e s∈Icc (0:ℝ) 1 := by
  unfold effectiveCavityPhaseRatio
  rw [degree_gate_windowClamp_eq hs,←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  exact effective_degree_cavity_native_mass_unit C τ M hM e _ (effective_log_phase_is_physical hh hs)

#print axioms effective_native_survival_phase_model
end
end JSP960.TrueFourCycle

