module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterTimeColumn
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Filter MeasureTheory JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

def Catalog.degreeGateClampedLogVector (C : Catalog (E:=E) (T:=T))
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T)) (h S a : ℝ) (k : Fin 4)
    (s : ℝ) : E→ℝ :=
  fun e=>(C.degreeGateParameterClampedLog M h S s e).vec a k

def Catalog.degreeGateClampedLogRhs (C : Catalog (E:=E) (T:=T))
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T)) (τ : T) (h S a : ℝ) (k : Fin 4)
    (s : ℝ) : E→ℝ :=
  fun e=>(C.degreeGateClampedLogField M τ h S s e).vec a k

def Catalog.degreeGateClampedHitVector (C : Catalog (E:=E) (T:=T))
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T)) (h S a : ℝ) (k : Fin 4)
    (s : ℝ) : C.GateMark→ℝ :=
  fun i=>(degreeGateParameterClampedHit M h S s i.1.1 i.1.2).vec a k

def Catalog.degreeGateClampedHitRhs (C : Catalog (E:=E) (T:=T))
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T)) (τ : T) (h S a : ℝ) (k : Fin 4)
    (s : ℝ) : C.GateMark→ℝ :=
  fun i=>(C.degreeGateClampedHitField M τ h S s i.1.1 i.1.2).vec a k

theorem degree_gate_clamped_log_vector_cont (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S a : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) (k : Fin 4) :
    Continuous (C.degreeGateClampedLogVector M h S a k) :=
  continuous_pi fun e=>DegreeGateParameterJet.joint_vec_section _
    (degree_gate_parameter_clamped_log_joint C τ M hM h S hh hS hCut e) a k

omit [DecidableEq T] [Fintype E] [Fintype T] in
theorem degree_gate_clamped_hit_vector_cont (C : Catalog (E:=E) (T:=T))
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (h S a : ℝ) (k : Fin 4) :
    Continuous (C.degreeGateClampedHitVector M h S a k) :=
  continuous_pi fun i=>DegreeGateParameterJet.joint_vec_section _
    (degree_gate_parameter_clamped_hit_joint M h S i.1.1 i.1.2) a k

theorem degree_gate_clamped_log_rhs_cont (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S a : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) (k : Fin 4) :
    Continuous (C.degreeGateClampedLogRhs M τ h S a k) :=
  continuous_pi fun e=>DegreeGateParameterJet.joint_vec_section _
    (degree_gate_clamped_log_field_joint C τ M hM h S hh hS hCut e) a k

theorem degree_gate_clamped_hit_rhs_cont (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S a : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) (k : Fin 4) :
    Continuous (C.degreeGateClampedHitRhs M τ h S a k) :=
  continuous_pi fun i=>DegreeGateParameterJet.joint_vec_section _
    (degree_gate_clamped_hit_field_joint C τ M hM h S hh hS hCut i.1.1 i.1.2) a k

end
end JSP960.BookPrivateCavity
