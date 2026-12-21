module

public import TerminalEdgeMassNativePrefixSignedAdjMean
public import BookJointSurvivalGeometry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_live_incidence_mean (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (h : ℝ) :
    (∑ e∈G.toFinset,(degreeGateIncDegree T e/h-1))=
      3*(T.card:ℝ)/h-(G.toFinset.card:ℝ) := by
  classical
  have hI (e : Edge) : degreeGateIncDegree T e=∑ q∈T,degreeGateIncWeight q e := by
    unfold degreeGateIncDegree degreeGateIncWeight
    rw [←sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hS (q : Offer) (hq : q∈T) : (∑ e∈G.toFinset,degreeGateIncWeight q e)=3 := by
    unfold degreeGateIncWeight
    rw [←sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    have H : G.toFinset.filter (fun e=>e∈q.edges)=faceEdges q := by
      ext e
      rw [mem_filter,mem_faceEdges,List.mem_toFinset]
      exact ⟨And.right,fun he=>⟨eligible_iff_edges.mp (hT q hq) e he,he⟩⟩
    rw [H,faceEdges_card]
    norm_num
  rw [sum_sub_distrib,←sum_div]
  simp_rw [hI]
  rw [sum_comm]
  rw [sum_congr rfl hS]
  simp [mul_comm]

theorem degree_gate_live_incidence_mean_from_triangles (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (h D : ℝ) (hh : 0<h)
    (hQ : |3*(T.card:ℝ)-(G.toFinset.card:ℝ)*h|≤D*(G.toFinset.card:ℝ)*h) :
    |∑ e∈G.toFinset,(degreeGateIncDegree T e/h-1)|≤D*(G.toFinset.card:ℝ) := by
  rw [degree_gate_live_incidence_mean _ _ hT]
  rw [show 3*(T.card:ℝ)/h-(G.toFinset.card:ℝ)=
    (3*(T.card:ℝ)-(G.toFinset.card:ℝ)*h)/h by field_simp; ring,
    abs_div,abs_of_nonneg hh.le]
  exact (div_le_iff₀ hh).mpr hQ

#print axioms degree_gate_live_incidence_mean_from_triangles
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
