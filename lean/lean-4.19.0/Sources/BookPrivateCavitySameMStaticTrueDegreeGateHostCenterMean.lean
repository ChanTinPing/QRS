module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostVertexJumpBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_vertex_center_sub {V : Type*} [Fintype V] (x y : V→ℝ) :
    degreeGateVectorCenter (fun v=>x v-y v)=(fun v=>degreeGateVectorCenter x v-degreeGateVectorCenter y v) := by
  funext v
  simp only [degreeGateVectorCenter,sum_sub_distrib,sub_div]
  ring

theorem degree_gate_vertex_center_mean_step {U V : Type*} [Fintype V]
    (A : Finset U) (f : U→V→ℝ) :
    degreeGateMeanStep A (fun u=>degreeGateVectorCenter (f u))=
      degreeGateVectorCenter (degreeGateMeanStep A f) := by
  funext v
  unfold degreeGateMeanStep degreeGateVectorCenter
  rw [sum_sub_distrib,sub_div,←sum_div,←sum_div]
  congr 1
  rw [sum_comm]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
