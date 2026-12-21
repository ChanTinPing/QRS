module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostVertexDrift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def degreeGateVectorSq {V : Type*} [Fintype V] (z : V→ℝ) : ℝ := ∑ v,(z v)^2

def degreeGateMeanStep {U V : Type*} (A : Finset U) (f : U→V→ℝ) (v : V) : ℝ :=
  (∑ u∈A,f u v)/(A.card:ℝ)

theorem degree_gate_step_vector_innovation {U V : Type*} [Fintype V]
    (A : Finset U) (hA : A.Nonempty) (f : U→V→ℝ) (z : V→ℝ) :
    (∑ u∈A,degreeGateVectorSq (fun v=>z v+f u v-degreeGateMeanStep A f v))/(A.card:ℝ)=
      degreeGateVectorSq z+(∑ u∈A,degreeGateVectorSq (f u))/(A.card:ℝ)-
      degreeGateVectorSq (degreeGateMeanStep A f) := by
  have hR : (A.card:ℝ)≠0 := Nat.cast_ne_zero.mpr hA.card_ne_zero
  let m := degreeGateMeanStep A f
  have hM (v : V) : (∑ u∈A,f u v)=(A.card:ℝ)*m v := by
    unfold m degreeGateMeanStep
    field_simp
  have hEq (v : V) :
      (∑ u∈A,(z v+f u v-m v)^2)=(A.card:ℝ)*(z v)^2+
        (∑ u∈A,(f u v)^2)-(A.card:ℝ)*(m v)^2 := by
    calc
      _ = ∑ u∈A,((z v-m v)^2+2*(z v-m v)*f u v+(f u v)^2) := by
        exact sum_congr rfl (fun u _=>by ring)
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,hM]
        ring
  unfold degreeGateVectorSq
  have hS : (∑ u∈A,∑ v,(z v+f u v-m v)^2) =
      (A.card:ℝ)*(∑ v,(z v)^2)+(∑ u∈A,∑ v,(f u v)^2)-(A.card:ℝ)*(∑ v,(m v)^2) := by
    rw [sum_comm]
    simp_rw [hEq,sum_sub_distrib,sum_add_distrib,←mul_sum]
    rw [sum_comm]
  change (∑ u∈A,∑ v,(z v+f u v-m v)^2)/(A.card:ℝ)=_
  rw [hS]
  field_simp
  ring

theorem degree_gate_vector_sq_nonnegative {V : Type*} [Fintype V] (z : V→ℝ) :
    0≤degreeGateVectorSq z := sum_nonneg fun _ _=>sq_nonneg _

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
