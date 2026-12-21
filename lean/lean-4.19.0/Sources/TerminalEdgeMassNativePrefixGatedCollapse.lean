module

public import TerminalEdgeMassNativePrefixFaceCollapse
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def degreeGateFacesOverlap (q τ : Offer) : Prop := ∃ e∈q.edges,e∈τ.edges

def degreeGateRootAttenuation (a : ℝ) (τ : Offer) (e : Edge) : ℝ :=
  if e∈τ.edges then 1-a else 1

def degreeGateFaceAttenuation (a : ℝ) (q τ : Offer) : ℝ :=
  if degreeGateFacesOverlap q τ then 1-a else 1

theorem degree_gate_root_and_child_face_attenuation (a : ℝ) (q τ : Offer) (e : Edge)
    (he : e∈q.edges) :
    degreeGateRootAttenuation a τ e*degreeGateAttenuation a e q τ =
      degreeGateFaceAttenuation a q τ := by
  by_cases h : degreeGateFacesOverlap q τ
  · by_cases ht : q=τ
    · subst τ
      simp [degreeGateRootAttenuation,degreeGateAttenuation,degreeGateAttenuated,
        degreeGateFaceAttenuation,he,h]
    · obtain ⟨x,hx,hxτ⟩ := h
      have hOv : degreeGateFacesOverlap q τ := ⟨x,hx,hxτ⟩
      by_cases hE : e=x
      · subst e
        have hA : ¬degreeGateAttenuated x q τ := by
          rintro ⟨_,y,hy,hyx,hyτ⟩
          exact hyx (degree_gate_affected_unique_child q τ ht y x hy hx hyτ hxτ)
        simp [degreeGateRootAttenuation,degreeGateAttenuation,degreeGateFaceAttenuation,hOv,hxτ,hA]
      · have heτ : e∉τ.edges := fun heτ=>hE (degree_gate_affected_unique_child q τ ht e x he hx heτ hxτ)
        have hA : degreeGateAttenuated e q τ := ⟨ht,x,hx,Ne.symm hE,hxτ⟩
        simp [degreeGateRootAttenuation,degreeGateAttenuation,degreeGateFaceAttenuation,hOv,heτ,hA]
  · have heτ : e∉τ.edges := fun heτ=>h ⟨e,he,heτ⟩
    have hA : ¬degreeGateAttenuated e q τ := by
      rintro ⟨_,x,hx,_,hxτ⟩
      exact h ⟨x,hx,hxτ⟩
    simp [degreeGateRootAttenuation,degreeGateAttenuation,degreeGateFaceAttenuation,h,heτ,hA]

theorem degree_gate_weighted_scalar_face_collapse (R : Finset Edge) (T : Finset Offer)
    (hT : ∀ q∈T,q.edges.toFinset⊆R) (a : ℝ) (τ : Offer) (F : Offer→ℝ) :
    (∑ e∈R,degreeGateRootAttenuation a τ e*
        (∑ q∈T.filter (fun q=>e∈q.edges),degreeGateAttenuation a e q τ*F q))=
      3*(∑ q∈T,degreeGateFaceAttenuation a q τ*F q) := by
  rw [mul_sum]
  simp_rw [mul_sum,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [←sum_filter]
  have hEq : R.filter (fun e=>e∈q.edges)=q.edges.toFinset := by
    ext e
    simp only [mem_filter,List.mem_toFinset]
    exact ⟨And.right,fun he=>⟨hT q hq (List.mem_toFinset.mpr he),he⟩⟩
  rw [hEq]
  simp_rw [←mul_assoc]
  rw [show (∑ e∈q.edges.toFinset,degreeGateRootAttenuation a τ e*
      degreeGateAttenuation a e q τ*F q)=
      ∑ _e∈q.edges.toFinset,degreeGateFaceAttenuation a q τ*F q by
        exact sum_congr rfl fun e he=>by
          rw [degree_gate_root_and_child_face_attenuation a q τ e (List.mem_toFinset.mp he)]]
  rw [sum_const,nsmul_eq_mul,degree_gate_offer_card]
  norm_num; ring

#print axioms degree_gate_weighted_scalar_face_collapse

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
