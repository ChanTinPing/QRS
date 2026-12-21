module

public import TerminalEdgeMassNativePrefixWeightedCubic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_native_weighted_first_force_algebra (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (τ : Offer) (hτ : τ∈T) (h : ℝ)
    (W : Offer→ℝ) (b J : Edge→ℝ) (D : Edge→Offer→ℝ) (e : Edge) :
    let C := T.filter fun q=>e∈q.edges
    let A := degreeGateWeightedAdj T h W b
    (-(b e/h)*(∑ q∈C,W q*((∑ f∈q.edges.toFinset.erase e,J f)+
      (∑ f∈q.edges.toFinset,D f q)-(if degreeGateAttenuated e q τ then (1:ℝ) else 0)))) =
      (∑ f∈G.toFinset,A e f*(degreeGateIncWeight τ f-J f))-
        (2*(b e/h)*W τ)*degreeGateIncWeight τ e-
        (b e/h)*(∑ q∈C,W q*∑ f∈q.edges.toFinset,D f q) := by
  intro C A
  have hS := degree_gate_weighted_source_exact T τ h W b e hτ
  have hN := degree_gate_face_weighted_matrix G T hT h W b J e
  have hI := degree_gate_face_weighted_matrix G T hT h W b (degreeGateIncWeight τ) e
  dsimp only [degreeGateFaceWeightedAction] at hS hN hI
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  dsimp only [A,C] at *
  have hE :
      (∑ f∈G.toFinset,degreeGateWeightedAdj T h W b e f * degreeGateIncWeight τ f)-
      (2 * (b e / h) * W τ) * degreeGateIncWeight τ e=
      (b e/h)*(∑ q∈T.filter (fun q=>e∈q.edges),W q*(if degreeGateAttenuated e q τ then 1 else 0)) := by
    rw [←hI]
    exact hS.symm
  linarith only [hN,hE.symm]

#print axioms degree_gate_native_weighted_first_force_algebra
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
