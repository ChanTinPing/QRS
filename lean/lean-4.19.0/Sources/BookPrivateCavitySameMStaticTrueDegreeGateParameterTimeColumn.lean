module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterTimeSelect
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Filter MeasureTheory JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

def Catalog.degreeGateClampedLogField (C : Catalog (E:=E) (T:=T))
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T)) (τ : T) (h S s : ℝ) (e : E) :
    DegreeGateParameterJet :=
  C.degreeGateParameterLogForce τ (C.degreeGateParameterClampedLog M h S s)
    (degreeGateParameterClampedHit M h S s) h e

def Catalog.degreeGateClampedHitField (C : Catalog (E:=E) (T:=T))
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T)) (τ : T) (h S s : ℝ) (e : E) (q : T) :
    DegreeGateParameterJet :=
  C.degreeGateParameterBody τ (C.degreeGateParameterClampedLog M h S s)
    (degreeGateParameterClampedHit M h S s) h e q

theorem degree_gate_clamped_log_field_joint (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) (e : E) :
    DegreeGateParameterJet.JointContinuous (fun s=>C.degreeGateClampedLogField M τ h S s e) := by
  apply degree_gate_parameter_logForce_joint
  · exact degree_gate_parameter_clamped_log_joint C τ M hM h S hh hS hCut
  · exact degree_gate_parameter_clamped_hit_joint M h S
  · exact fun g q a s=>(degree_gate_parameter_clamped_hit_lt_one C τ M hM h S hh hS hCut s g q a).ne

theorem degree_gate_clamped_hit_field_joint (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) (e : E) (q : T) :
    DegreeGateParameterJet.JointContinuous (fun s=>C.degreeGateClampedHitField M τ h S s e q) := by
  apply degree_gate_parameter_body_joint
  · exact degree_gate_parameter_clamped_log_joint C τ M hM h S hh hS hCut
  · exact fun g=>degree_gate_parameter_clamped_hit_joint M h S g q
  · exact fun g a s=>(degree_gate_parameter_clamped_hit_lt_one C τ M hM h S hh hS hCut s g q a).ne

theorem degree_gate_clamped_log_field_integral (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (a t : ℝ) (ha : a∈Icc (0:ℝ) 1) (ht : t∈Icc 0 S) (e : E) (k : Fin 4) :
    (C.degreeGateParameterClampedLog M h S t e).vec a k =
      ∫ u in (0:ℝ)..t,(C.degreeGateClampedLogField M τ h S u e).vec a k := by
  rw [←DegreeGateParameterJet.integral_vec]
  have L := (degree_gate_parameter_actual_flow C τ M hM h S hh hS hCut H t ht).1 e
  exact DegreeGateParameterJet.vec_eq_of_all _ _ a k (L.1 ha) (L.2.1 ha) (L.2.2.1 ha) (L.2.2.2 ha)

theorem degree_gate_clamped_hit_field_integral (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (a t : ℝ) (ha : a∈Icc (0:ℝ) 1) (ht : t∈Icc 0 S) (e : E) (q : T) (hq : q∈C.offers e) (k : Fin 4) :
    (degreeGateParameterClampedHit M h S t e q).vec a k =
      ∫ u in (0:ℝ)..t,(C.degreeGateClampedHitField M τ h S u e q).vec a k := by
  rw [←DegreeGateParameterJet.integral_vec]
  have L := (degree_gate_parameter_actual_flow C τ M hM h S hh hS hCut H t ht).2 e q hq
  exact DegreeGateParameterJet.vec_eq_of_all _ _ a k (L.1 ha) (L.2.1 ha) (L.2.2.1 ha) (L.2.2.2 ha)

end
end JSP960.BookPrivateCavity
