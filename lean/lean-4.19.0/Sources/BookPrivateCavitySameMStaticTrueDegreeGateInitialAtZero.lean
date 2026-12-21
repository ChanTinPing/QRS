module

public import BookPrivateCavitySameMStaticTrueDegreeGateNormalizedRow
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal BigOperators Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

def degreeGateNormHorizon (h : ℝ) := Real.log (1+2*h)/2

theorem degree_gate_normal_time_zero (h : ℝ) : degreeGateTime h 0=0 := by
  simp [degreeGateTime]

theorem degree_gate_normal_horizon_pos (h : ℝ) (hh : 0<h) : 0<degreeGateNormHorizon h := by
  unfold degreeGateNormHorizon
  exact div_pos (Real.log_pos (by linarith)) (by norm_num)

theorem degree_gate_normal_time_interval (h s : ℝ) (hh : 0<h)
    (hs : s∈Set.Ioo 0 (degreeGateNormHorizon h)) : degreeGateTime h s∈Set.Ioo 0 1 := by
  unfold degreeGateTime
  have hE : 1<Real.exp (2*s) := Real.one_lt_exp_iff.mpr (by linarith [hs.1])
  have hE' : Real.exp (2*s)<1+2*h := by
    have hM := Real.exp_lt_exp.mpr (show 2*s<Real.log (1+2*h) from by
      have H := hs.2
      unfold degreeGateNormHorizon at H
      linarith)
    rwa [Real.exp_log (by positivity : 0<1+2*h)] at hM
  exact ⟨div_pos (by linarith) (by positivity),
    (div_lt_iff₀ (by positivity : 0<2*h)).mpr (by linarith)⟩

theorem degree_gate_normal_initial_zero (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] {B : ℝ} (hB₀ : 0≤B) (hB : ∀ e,(C.offers e).card≤B)
    (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    (h : ℝ) :
    (∀ e q,degreeGateNormalHit M h e q 0=0) ∧
      (∀ e,C.degreeGateNormalLog M h e 0=0) := by
  have hJ (e : E) (q : T) : degreeGateNormalHit M h e q 0=0 := by
    unfold degreeGateNormalHit
    rw [degree_gate_normal_time_zero]
    have H := degree_gate_limit_fixed_point C τ a hB₀ hB M hM e q ⟨0,by simp⟩
    simpa using H
  refine ⟨hJ,fun e=>?_⟩
  simp [Catalog.degreeGateNormalLog,degreeGateRegularLog,degreeGateRegularProduct,hJ]
end
end JSP960.BookPrivateCavity
