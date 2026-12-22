module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedIncidence
@[expose] public section

/-! The scalar physical survival equation sees one common integrand
per triangle. Counting the root attenuation before taking errors
avoids three separate pointwise bounds. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def degreeGateDistinctOverlap (q τ : Offer) : Prop :=
  q≠τ ∧ ∃ e∈q.edges,e∈τ.edges

theorem degree_gate_face_attenuation_sum (a : ℝ) (q τ : Offer) :
    (∑ e∈q.edges.toFinset,degreeGateAttenuation a e q τ)=
      3-2*a*(if degreeGateDistinctOverlap q τ then 1 else 0) := by
  by_cases h : degreeGateDistinctOverlap q τ
  · obtain ⟨hNe,e,he,heτ⟩ := h
    have hA (j : Edge) : degreeGateAttenuated j q τ↔j≠e := by
      constructor
      · rintro ⟨_,k,hk,hkj,hkτ⟩
        have hke := degree_gate_affected_unique_child q τ hNe k e hk he hkτ heτ
        rwa [hke,ne_comm] at hkj
      · intro hj
        exact ⟨hNe,e,he,hj.symm,heτ⟩
    have hCard : (q.edges.toFinset.erase e).card=2 := by
      rw [card_erase_of_mem (List.mem_toFinset.mpr he),degree_gate_offer_card]
    have hSplit := sum_erase_add (q.edges.toFinset) (f:=fun j=>degreeGateAttenuation a j q τ)
      (List.mem_toFinset.mpr he)
    have hVal : (∑ j∈q.edges.toFinset.erase e,degreeGateAttenuation a j q τ)=2*(1-a) := by
      rw [show (∑ j∈q.edges.toFinset.erase e,degreeGateAttenuation a j q τ)=
        ∑ _j∈q.edges.toFinset.erase e,(1-a) by
          exact sum_congr rfl (fun j hj=>by simp [degreeGateAttenuation,hA,(mem_erase.mp hj).1])]
      rw [sum_const,nsmul_eq_mul,hCard]
      norm_num
    have hOv : degreeGateDistinctOverlap q τ := ⟨hNe,e,he,heτ⟩
    rw [←hSplit,hVal]
    simp only [degreeGateAttenuation,hA,ne_eq,not_true_eq_false,ite_false,ite_eq_left hOv,mul_one]
    ring
  · have hA (e : Edge) : ¬degreeGateAttenuated e q τ := by
      rintro ⟨hne,x,hx,_,hxτ⟩
      exact h ⟨hne,x,hx,hxτ⟩
    simp [degreeGateAttenuation,hA,h,degree_gate_offer_card]

theorem degree_gate_scalar_survival_face_collapse (R : Finset Edge) (T : Finset Offer)
    (hT : ∀ q∈T,q.edges.toFinset⊆R) (a : ℝ) (τ : Offer) (F : Offer→ℝ) :
    (∑ e∈R,∑ q∈T.filter (fun q=>e∈q.edges),degreeGateAttenuation a e q τ*F q)=
      ∑ q∈T,(3-2*a*(if degreeGateDistinctOverlap q τ then 1 else 0))*F q := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [←sum_filter]
  have hEq : R.filter (fun e=>e∈q.edges)=q.edges.toFinset := by
    ext e
    simp only [mem_filter,List.mem_toFinset]
    exact ⟨And.right,fun he=>⟨hT q hq (List.mem_toFinset.mpr he),he⟩⟩
  rw [hEq,←sum_mul,degree_gate_face_attenuation_sum]

#print axioms degree_gate_scalar_survival_face_collapse

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
