module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostThirdProfile
public import BookPrivateCavitySameMStaticTrueDegreeGateHostZeroFirstProfile
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset Set Filter JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

omit [DecidableEq T] [Fintype E] [Fintype T] in
theorem degree_gate_parameter_hit_coherent (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (h S s : ℝ) (hs : s∈Set.Icc 0 S) (e : E) (q : T) :
    degreeGateParameterClampedHit M h S s e q=degreeGateParameterClampedHit M h s s e q := by
  unfold degreeGateParameterClampedHit
  rw [degree_gate_windowClamp_eq hs,degree_gate_windowClamp_eq ⟨hs.1,le_rfl⟩]

omit [DecidableEq T] [Fintype E] [Fintype T] in
theorem degree_gate_parameter_log_coherent (C : Catalog (E:=E) (T:=T))
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T)) (h S s : ℝ) (hs : s∈Set.Icc 0 S) (e : E) :
    C.degreeGateParameterClampedLog M h S s e=C.degreeGateParameterClampedLog M h s s e := by
  unfold Catalog.degreeGateParameterClampedLog
  rw [degree_gate_windowClamp_eq hs,degree_gate_windowClamp_eq ⟨hs.1,le_rfl⟩]

end
end JSP960.BookPrivateCavity
