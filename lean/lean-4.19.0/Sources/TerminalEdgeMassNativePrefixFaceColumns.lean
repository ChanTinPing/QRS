module

public import TerminalEdgeMassNativePrefixGatedCollapse
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_face_overlap_incidence (q τ : Offer) :
    (if degreeGateFacesOverlap q τ then (1:ℝ) else 0) =
      (∑ e∈q.edges.toFinset,degreeGateIncWeight τ e)-(if q=τ then 2 else 0) := by
  by_cases h : q=τ
  · subst τ
    have hQ : degreeGateFacesOverlap q q := by
      have ht : (q.edges.toFinset).Nonempty := card_pos.mp (degree_gate_offer_card q ▸ (by decide : 0<3))
      obtain ⟨e,he⟩ := ht
      exact ⟨e,List.mem_toFinset.mp he,List.mem_toFinset.mp he⟩
    rw [ite_eq_left hQ,ite_eq_left rfl]
    have hsum : (∑ e∈q.edges.toFinset,degreeGateIncWeight q e) =
        ∑ _e∈q.edges.toFinset,(1:ℝ) := by
      exact sum_congr rfl (fun e he=>by simp [degreeGateIncWeight,List.mem_toFinset.mp he])
    rw [hsum,sum_const,nsmul_eq_mul,degree_gate_offer_card]
    norm_num
  · rw [ite_eq_right h,sub_zero]
    unfold degreeGateIncWeight
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    by_cases hh : degreeGateFacesOverlap q τ
    · obtain ⟨e,he,heτ⟩ := hh
      have hh' : degreeGateFacesOverlap q τ := ⟨e,he,heτ⟩
      rw [ite_eq_left hh']
      have hS : q.edges.toFinset.filter (fun x=>x∈τ.edges)={e} := by
        ext x
        simp only [mem_filter,List.mem_toFinset,mem_singleton]
        exact ⟨fun H=>degree_gate_affected_unique_child q τ h x e H.1 he H.2 heτ,
          fun H=>by rw [H]; exact ⟨he,heτ⟩⟩
      rw [hS,card_singleton,Nat.cast_one]
    · rw [ite_eq_right hh]
      have hS : q.edges.toFinset.filter (fun x=>x∈τ.edges)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        exact hh ⟨e,List.mem_toFinset.mp (mem_filter.mp he).1,(mem_filter.mp he).2⟩
      rw [hS,card_empty,Nat.cast_zero]

theorem degree_gate_face_restricted_first_column (T : Finset Offer) (q : Offer)
    (hq : q∈T) (F : Offer→ℝ) :
    (∑ τ∈T,(if degreeGateFacesOverlap q τ then (1:ℝ) else 0)*F τ) =
      (∑ e∈q.edges.toFinset,∑ τ∈T,degreeGateIncWeight τ e*F τ)-2*F q := by
  simp_rw [degree_gate_face_overlap_incidence,sub_mul,sum_sub_distrib,sum_mul]
  rw [sum_comm (s:=T) (t:=q.edges.toFinset)]
  congr 1
  rw [sum_eq_single q]
  · simp
  · intro t ht hne
    simp [Ne.symm hne]
  · intro hno
    exact False.elim (hno hq)

#print axioms degree_gate_face_restricted_first_column

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
