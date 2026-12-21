module

public import TerminalEdgeMassNativePrefixFaceGram
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_restricted_face_incidence_gram (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (τ : Offer) (hτ : τ∈T) (e : Edge) :
    (∑ q∈T,degreeGateIncWeight q e*(if degreeGateFacesOverlap q τ then (1:ℝ) else 0))=
      ((degreeGateIncDegree T e-2)*degreeGateIncWeight τ e+
        (∑ f∈G.toFinset,degreeGateTriangleAdj T e f*degreeGateIncWeight τ f)) := by
  let R := G.toFinset
  have hQ (q : Offer) (hq : q∈T) : q.edges.toFinset⊆R := by
    intro f hf
    exact List.mem_toFinset.mpr (eligible_iff_edges.mp (hT q hq) f (List.mem_toFinset.mp hf))
  have hExp (q : Offer) (hq : q∈T) :
      (if degreeGateFacesOverlap q τ then (1:ℝ) else 0)=
        (∑ f∈R,degreeGateIncWeight q f*degreeGateIncWeight τ f)-(if q=τ then 2 else 0) := by
    rw [degree_gate_face_overlap_incidence,degree_gate_face_linear_as_incidence_sum R q (hQ q hq)]
  rw [sum_congr rfl (fun q hq=>congrArg (fun x=>degreeGateIncWeight q e*x) (hExp q hq))]
  simp only [mul_sub,sum_sub_distrib,mul_ite,mul_zero]
  have hQDiag : (∑ q∈T,if q=τ then degreeGateIncWeight q e*2 else 0)=2*degreeGateIncWeight τ e := by
    rw [sum_eq_single τ]
    · simp [mul_comm]
    · intro q hq hne
      simp [hne]
    · exact fun hh=>(hh hτ).elim
  rw [hQDiag]
  have hS :
      (∑ q∈T,degreeGateIncWeight q e*(∑ f∈R,degreeGateIncWeight q f*degreeGateIncWeight τ f)) =
        ∑ f∈R,((if e=f then degreeGateIncDegree T e else 0)+degreeGateTriangleAdj T e f)*degreeGateIncWeight τ f := by
    simp only [mul_sum,←mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl (fun f _=>by rw [←sum_mul,degree_gate_incidence_gram])
  rw [hS]
  simp only [add_mul,sum_add_distrib,ite_mul,zero_mul]
  have heDiag :
      (∑ f∈R,if e=f then degreeGateIncDegree T e*degreeGateIncWeight τ f else 0)=
        degreeGateIncDegree T e*degreeGateIncWeight τ e := by
    rw [sum_eq_single e]
    · simp
    · intro f hf hne
      simp [Ne.symm hne]
    · intro hE
      have hn : ¬e∈τ.edges := fun hh=>hE (hQ τ hτ (List.mem_toFinset.mpr hh))
      simp [degreeGateIncWeight,hn]
  rw [heDiag]
  ring

theorem degree_gate_face_restricted_gram_form (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (J : Edge→Offer→ℝ) :
    (∑ q∈T,∑ τ∈T,(if degreeGateFacesOverlap q τ then (1:ℝ) else 0)*(∑ e∈q.edges.toFinset,J e τ))=
      ∑ e∈G.toFinset,∑ τ∈T,(((degreeGateIncDegree T e-2)*degreeGateIncWeight τ e)+
        (∑ f∈G.toFinset,degreeGateTriangleAdj T e f*degreeGateIncWeight τ f))*J e τ := by
  let R := G.toFinset
  have hQ (q : Offer) (hq : q∈T) : q.edges.toFinset⊆R := by
    intro f hf
    exact List.mem_toFinset.mpr (eligible_iff_edges.mp (hT q hq) f (List.mem_toFinset.mp hf))
  have hS (q : Offer) (hq : q∈T) :
      (∑ τ∈T,(if degreeGateFacesOverlap q τ then (1:ℝ) else 0)*(∑ e∈q.edges.toFinset,J e τ)) =
      ∑ e∈R,∑ τ∈T,(degreeGateIncWeight q e*(if degreeGateFacesOverlap q τ then (1:ℝ) else 0))*J e τ := by
    simp_rw [degree_gate_face_linear_as_incidence_sum R q (hQ q hq),mul_sum,←mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    exact sum_congr rfl (fun τ _=>by rw [mul_comm (degreeGateIncWeight q e)])
  rw [sum_congr rfl hS,sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  apply sum_congr rfl
  intro τ hτ
  rw [←sum_mul,degree_gate_restricted_face_incidence_gram G T hT τ hτ e]

#print axioms degree_gate_face_restricted_gram_form
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
