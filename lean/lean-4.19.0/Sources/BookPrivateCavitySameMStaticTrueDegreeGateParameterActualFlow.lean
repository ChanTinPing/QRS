module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterIntegralFlow
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterClampedFlow
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterClampedInitial
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal Classical Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_parameter_actual_flow (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (t : ℝ) (ht : t∈Icc (0:ℝ) S) :
    let Z := C.degreeGateParameterClampedLog M h S
    let Y := degreeGateParameterClampedHit M h S
    let L := fun e => DegreeGateParameterJet.integral (fun s=>C.degreeGateParameterLogForce τ (Z s) (Y s) h e) t
    let I := fun e q => DegreeGateParameterJet.integral (fun s=>C.degreeGateParameterBody τ (Z s) (Y s) h e q) t
    let same := fun (A B : DegreeGateParameterJet) =>
      EqOn A.v B.v (Icc (0:ℝ) 1) ∧ EqOn A.d B.d (Icc (0:ℝ) 1) ∧
      EqOn A.dd B.dd (Icc (0:ℝ) 1) ∧ EqOn A.ddd B.ddd (Icc (0:ℝ) 1)
    (∀ e,same (Z t e) (L e)) ∧ (∀ e q,q∈C.offers e→same (Y t e q) (I e q)) := by
  intro Z Y L I same
  have hw := degree_gate_parameter_clamped_wellFormed C τ M hM h S hh hS hCut
  have hPos (s : ℝ) (e : E) (q : T) (a : ℝ) : (Y s e q).v a<1 :=
    degree_gate_parameter_clamped_hit_lt_one C τ M hM h S hh hS hCut s e q a
  have hZ (e : E) : DegreeGateParameterJet.JointContinuous (fun s=>Z s e) :=
    degree_gate_parameter_clamped_log_joint C τ M hM h S hh hS hCut e
  have hY (e : E) (q : T) : DegreeGateParameterJet.JointContinuous (fun s=>Y s e q) :=
    degree_gate_parameter_clamped_hit_joint M h S e q
  constructor
  · intro e
    exact degree_gate_parameter_integral_flow (fun s=>Z s e)
      (fun s=>C.degreeGateParameterLogForce τ (Z s) (Y s) h e) S (hZ e)
      (degree_gate_parameter_logForce_joint C τ Z Y h e hZ hY (fun e q a s=>(hPos s e q a).ne))
      (fun s _=>hw.2 s e)
      (fun s _=>degree_gate_parameter_logForce_wellFormed C τ (Z s) (Y s) h e _ (hw.2 s) (hw.1 s)
        (fun e q a _=>hPos s e q a))
      (fun a ha=>(degree_gate_parameter_clamped_initial C τ M hM a ha h S hS).2 e)
      (fun a ha s hs=>(degree_gate_parameter_clamped_value_flow C τ M hM a ha h S hh hS hCut H s hs).1 e)
      t ht
  · intro e q hq
    exact degree_gate_parameter_integral_flow (fun s=>Y s e q)
      (fun s=>C.degreeGateParameterBody τ (Z s) (Y s) h e q) S (hY e q)
      (degree_gate_parameter_body_joint C τ Z Y h e q hZ (fun g=>hY g q) (fun g a s=>(hPos s g q a).ne))
      (fun s _=>hw.1 s e q)
      (fun s _=>degree_gate_parameter_body_wellFormed C τ (Z s) (Y s) h e q _ (hw.2 s)
        (fun g=>hw.1 s g q) (fun g a _=>hPos s g q a))
      (fun a ha=>(degree_gate_parameter_clamped_initial C τ M hM a ha h S hS).1 e q)
      (fun a ha s hs=>(degree_gate_parameter_clamped_value_flow C τ M hM a ha h S hh hS hCut H s hs).2 e q hq)
      t ht

end
end JSP960.BookPrivateCavity
