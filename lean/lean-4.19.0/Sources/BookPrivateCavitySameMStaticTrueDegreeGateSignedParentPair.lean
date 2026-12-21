module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedIncidence
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators Classical
noncomputable section

theorem degree_gate_parent_affected_total (t τ : Offer) (ht : t≠τ)
    (g : Edge) (hg : g∈t.edges) (hgτ : g∈τ.edges) :
    (∑ e∈t.edges.toFinset, if degreeGateAttenuated e t τ then (1:ℝ) else 0) = 2 := by
  classical
  have hEq (e : Edge) : degreeGateAttenuated e t τ ↔ e≠g := by
    constructor
    · rintro ⟨_,j,hj,hje,hjτ⟩
      have hJ := degree_gate_affected_unique_child t τ ht j g hj hg hjτ hgτ
      exact Ne.symm (hJ ▸ hje)
    · intro h
      exact ⟨ht,g,hg,Ne.symm h,hgτ⟩
  simp only [hEq]
  rw [←Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,mul_one]
  have hF : (t.edges.toFinset.filter fun e=>e≠g)=t.edges.toFinset.erase g := by
    ext x
    simp [and_comm]
  rw [hF,card_erase_of_mem (List.mem_toFinset.mpr hg),degree_gate_offer_card]
  norm_num

theorem degree_gate_exact_parent_count (A : Finset Offer) (t : Offer) (ht : t∈A) (e g j : Edge)
    (heg : e≠g) (hej : e≠j) (hgj : g≠j)
    (hg : g∈t.edges) (hj : j∈t.edges)
    (hChildren : ∀ x∈t.edges,x≠e → x=g ∨ x=j) :
    (∑ τ∈A, (if degreeGateAttenuated e t τ then (1:ℝ) else 0)*
      (∑ b∈t.edges.toFinset, if degreeGateAttenuated b t τ then (1:ℝ) else 0)) =
        2*(degreeGateIncDegree A g+degreeGateIncDegree A j-2) := by
  classical
  have hLocal (τ : Offer) :
      (if degreeGateAttenuated e t τ then (1:ℝ) else 0)*
      (∑ b∈t.edges.toFinset, if degreeGateAttenuated b t τ then (1:ℝ) else 0) =
      2*(degreeGateIncWeight τ g+degreeGateIncWeight τ j-(if τ=t then 2 else 0)) := by
    by_cases hτ : τ=t
    · subst τ
      norm_num [degreeGateAttenuated,degreeGateIncWeight,hg,hj]
    · have hτ' := Ne.symm hτ
      have hEquiv : degreeGateAttenuated e t τ ↔ g∈τ.edges ∨ j∈τ.edges := by
        constructor
        · rintro ⟨_,x,hx,hxe,hxτ⟩
          rcases hChildren x hx hxe with rfl|rfl
          · exact Or.inl hxτ
          · exact Or.inr hxτ
        · rintro (h|h)
          · exact ⟨hτ',g,hg,Ne.symm heg,h⟩
          · exact ⟨hτ',j,hj,Ne.symm hej,h⟩
      by_cases hgτ : g∈τ.edges <;> by_cases hjτ : j∈τ.edges
      · exact False.elim (hgj (degree_gate_affected_unique_child t τ hτ' g j hg hj hgτ hjτ))
      · simp [hEquiv,degreeGateIncWeight,hgτ,hjτ,hτ,degree_gate_parent_affected_total t τ hτ' g hg hgτ]
      · simp [hEquiv,degreeGateIncWeight,hgτ,hjτ,hτ,degree_gate_parent_affected_total t τ hτ' j hj hjτ]
      · simp [hEquiv,degreeGateIncWeight,hgτ,hjτ,hτ]
  simp only [hLocal,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',ht,if_true]
  have hSum (q : Edge) : (∑ τ∈A,degreeGateIncWeight τ q)=degreeGateIncDegree A q := by
    simp [degreeGateIncWeight,degreeGateIncDegree,←Finset.sum_filter]
  rw [hSum,hSum]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
