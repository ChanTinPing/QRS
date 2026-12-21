module

public import TerminalEdgeMassNativePrefixWeightedForce
public import TerminalEdgeMassNativePrefixFaceCollapse
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_sum_paid_gate_atoms (q τ : Offer) :
    (∑ f∈q.edges.toFinset,if degreeGateAttenuated f q τ then (1:ℝ) else 0) =
      2*(if degreeGateDistinctOverlap q τ then 1 else 0) := by
  have H := degree_gate_face_attenuation_sum 1 q τ
  have hh (f : Edge) : degreeGateAttenuation 1 f q τ =
      1-(if degreeGateAttenuated f q τ then (1:ℝ) else 0) := by
    unfold degreeGateAttenuation
    split_ifs <;> norm_num
  simp_rw [hh] at H
  rw [sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,degree_gate_offer_card] at H
  push_cast at H
  linarith only [H]

theorem degree_gate_distinct_gate_incidence {e : Edge} {q τ : Offer} (he : e∈q.edges) :
    (if degreeGateDistinctOverlap q τ then (1:ℝ) else 0) =
      (if degreeGateAttenuated e q τ then 1 else 0)+degreeGateIncWeight τ e-
        (if q=τ then 1 else 0) := by
  by_cases H : q=τ
  · subst τ
    simp [degreeGateDistinctOverlap,degreeGateAttenuated,degreeGateIncWeight,he]
  · by_cases h : e∈τ.edges
    · have hh : degreeGateDistinctOverlap q τ := ⟨H,e,he,h⟩
      have hN : ¬degreeGateAttenuated e q τ := by
        rintro ⟨_,j,hj,hn,hjτ⟩
        exact hn (degree_gate_affected_unique_child q τ H j e hj he hjτ h)
      simp [hh,H,h,hN,degreeGateIncWeight]
    · have hEq : degreeGateDistinctOverlap q τ ↔ degreeGateAttenuated e q τ := by
        constructor
        · rintro ⟨hne,j,hj,hjτ⟩
          exact ⟨hne,j,hj,fun hje=>h (hje ▸ hjτ),hjτ⟩
        · rintro ⟨hne,j,hj,_,hjτ⟩
          exact ⟨hne,j,hj,hjτ⟩
      simp [H,h,hEq,degreeGateIncWeight]

theorem degree_gate_weighted_hit_atoms (T : Finset Offer) (τ : Offer) (hτ : τ∈T)
    (b : Edge→ℝ) (W : Offer→ℝ) (h : ℝ) (e : Edge) :
    let C := T.filter (fun q=>e∈q.edges)
    (b e/h)*(∑ q∈C,W q*(∑ f∈q.edges.toFinset,if degreeGateAttenuated f q τ then (1:ℝ) else 0)) =
      2*degreeGateFaceWeightedAction T h W b (degreeGateIncWeight τ) e+
       (2*(b e/h)*(∑ q∈C,W q)-6*(b e/h)*W τ)*degreeGateIncWeight τ e := by
  intro C
  let I := degreeGateIncWeight τ
  have hF (q : Offer) (hq : q∈C) :
      (∑ f∈q.edges.toFinset,if degreeGateAttenuated f q τ then (1:ℝ) else 0)=
        2*((if degreeGateAttenuated e q τ then 1 else 0)+I e-(if q=τ then 1 else 0)) := by
    rw [degree_gate_sum_paid_gate_atoms,degree_gate_distinct_gate_incidence ((mem_filter.mp hq).2)]
  have hS := degree_gate_weighted_source_exact T τ h W b e hτ
  change (b e/h)*(∑ q∈C,_)=_
  rw [sum_congr rfl (fun q hq=>congrArg (fun z=>W q*z) (hF q hq))]
  have hDiag : (∑ q∈C,W q*(if q=τ then (1:ℝ) else 0))=W τ*I e := by
    simp_rw [mul_ite,mul_one,mul_zero]
    rw [sum_ite_eq']
    by_cases h' : e∈τ.edges <;> simp [C,I,degreeGateIncWeight,h',hτ]
  have hAlg (q : Offer) :
      W q*(2*((if degreeGateAttenuated e q τ then 1 else 0)+I e-(if q=τ then 1 else 0)))=
      2*(W q*(if degreeGateAttenuated e q τ then 1 else 0))+2*(W q*I e)-
         2*(W q*(if q=τ then 1 else 0)) := by ring
  simp only [hAlg,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul,hDiag]
  change (b e/h)*(∑ q∈C,_) = _ at hS
  nlinarith only [hS]

#print axioms degree_gate_weighted_hit_atoms
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
