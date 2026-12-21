module

public import TerminalEdgeMassNativePrefixFaceColumns
public import TerminalEdgeMassNativePrefixSignedAdjMean
@[expose] public section

/-! The scalar face square is an exact quadratic form of the physical
incidence Gram. No pointwise codegree approximation is needed. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_face_linear_as_incidence_sum (R : Finset Edge) (q : Offer)
    (hQ : q.edges.toFinset⊆R) (f : Edge→ℝ) :
    (∑ e∈q.edges.toFinset,f e)=∑ e∈R,degreeGateIncWeight q e*f e := by
  unfold degreeGateIncWeight
  simp_rw [ite_mul,one_mul,zero_mul]
  rw [←sum_filter]
  congr 1
  ext e
  simp only [mem_filter,List.mem_toFinset]
  exact ⟨fun he=>⟨hQ (List.mem_toFinset.mpr he),he⟩,And.right⟩

theorem degree_gate_face_square_incidence_form (R : Finset Edge) (T : Finset Offer)
    (hT : ∀ q∈T,q.edges.toFinset⊆R) (f : Edge→ℝ) :
    (∑ q∈T,(∑ e∈q.edges.toFinset,f e)^2)=
      ∑ e∈R,∑ j∈R,((if e=j then degreeGateIncDegree T e else 0)+
        degreeGateTriangleAdj T e j)*(f e*f j) := by
  have hSquare (q : Offer) (hq : q∈T) :
      (∑ e∈q.edges.toFinset,f e)^2=
      ∑ e∈R,∑ j∈R,(degreeGateIncWeight q e*degreeGateIncWeight q j)*(f e*f j) := by
    rw [degree_gate_face_linear_as_incidence_sum R q (hT q hq),pow_two,sum_mul]
    apply sum_congr rfl
    intro e _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [sum_congr rfl hSquare,sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←sum_mul,degree_gate_incidence_gram]

theorem degree_gate_face_square_coefficient_form (R : Finset Edge) (T U : Finset Offer)
    (hT : ∀ q∈T,q.edges.toFinset⊆R) (f : Offer→Edge→ℝ) :
    (∑ q∈T,∑ τ∈U,(∑ e∈q.edges.toFinset,f τ e)^2)=
      ∑ e∈R,∑ j∈R,((if e=j then degreeGateIncDegree T e else 0)+
        degreeGateTriangleAdj T e j)*(∑ τ∈U,f τ e*f τ j) := by
  rw [sum_comm]
  simp_rw [degree_gate_face_square_incidence_form R T hT]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]

#print axioms degree_gate_face_square_coefficient_form

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
