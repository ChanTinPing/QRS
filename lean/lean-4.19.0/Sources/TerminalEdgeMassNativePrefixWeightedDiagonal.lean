module

public import TerminalEdgeMassNativePrefixWeightedDenomLeading
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_weighted_first_diagonal_split (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (τ : Offer) (hτ : τ∈T)
    (h s : ℝ) (W : Offer→ℝ) (b J : Edge→ℝ) (D : Edge→Offer→ℝ) (e : Edge) :
    let C := T.filter (fun q=>e∈q.edges)
    let A := degreeGateWeightedAdj T h W b
    let I := degreeGateIncWeight τ
    let R (f : Edge) (q : Offer) := D f q+(s/h)*(if degreeGateAttenuated f q τ then 1 else 0)
    let Δ := (b e/h)*(∑ q∈C,W q)
    (-(b e/h)*(∑ q∈C,W q*((∑ f∈q.edges.toFinset.erase e,J f)+
      (∑ f∈q.edges.toFinset,D f q)-(if degreeGateAttenuated e q τ then (1:ℝ) else 0)))) =
      (∑ f∈G.toFinset,A e f*(I f-J f))+
      (2*s/h)*(∑ f∈G.toFinset,A e f*I f)+
      ((2*s/h)*Δ-(2*(b e/h)*W τ)*(1+3*s/h))*I e-
      (b e/h)*(∑ q∈C,W q*∑ f∈q.edges.toFinset,R f q) := by
  intro C A I R Δ
  rw [degree_gate_native_weighted_first_force_algebra G T hT τ hτ h W b J D e]
  have hD (q : Offer) : (∑ f∈q.edges.toFinset,D f q)=
      (∑ f∈q.edges.toFinset,R f q)-
        (s/h)*(∑ f∈q.edges.toFinset,if degreeGateAttenuated f q τ then (1:ℝ) else 0) := by
    simp only [R,sum_add_distrib,←mul_sum]
    ring
  have hQ :
      (b e/h)*(∑ q∈C,W q*∑ f∈q.edges.toFinset,D f q)=
      (b e/h)*(∑ q∈C,W q*∑ f∈q.edges.toFinset,R f q)-
      (s/h)*((b e/h)*(∑ q∈C,W q*(∑ f∈q.edges.toFinset,
        if degreeGateAttenuated f q τ then (1:ℝ) else 0))) := by
    simp only [hD,mul_sub,sum_sub_distrib,mul_left_comm (W _) (s/h),←mul_sum]
    ring
  change _-(b e/h)*(∑ q∈C,W q*∑ f∈q.edges.toFinset,D f q)=_
  rw [hQ,degree_gate_weighted_hit_atoms T τ hτ b W h e,
    degree_gate_face_weighted_matrix G T hT h W b]
  dsimp only [Δ,A,I]
  ring

#print axioms degree_gate_weighted_first_diagonal_split
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
