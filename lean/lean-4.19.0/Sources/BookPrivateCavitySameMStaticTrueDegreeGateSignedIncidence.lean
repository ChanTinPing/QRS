module

public import BookPrivateCavitySameMStaticTrueDegreeGateAttenuation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators Classical
noncomputable section

def degreeGateIncWeight (T : Offer) (e : Edge) : ℝ := if e∈T.edges then 1 else 0

def degreeGateTriangleAdj (A : Finset Offer) (e g : Edge) : ℝ :=
  if e=g then 0 else ((A.filter fun t => e∈t.edges ∧ g∈t.edges).card : ℝ)

def degreeGateIncDegree (A : Finset Offer) (e : Edge) : ℝ :=
  ((A.filter fun t => e∈t.edges).card : ℝ)

theorem degree_gate_incidence_gram (A : Finset Offer) (e g : Edge) :
    (∑ T∈A, degreeGateIncWeight T e * degreeGateIncWeight T g) =
      (if e=g then degreeGateIncDegree A e else 0) + degreeGateTriangleAdj A e g := by
  classical
  have hAll : (∑ T∈A, degreeGateIncWeight T e * degreeGateIncWeight T g) =
      ((A.filter fun t => e∈t.edges ∧ g∈t.edges).card : ℝ) := by
    calc
      _ = ∑ T ∈ A, (if e∈T.edges ∧ g∈T.edges then (1:ℝ) else 0) := ?_
      _ = _ := by rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    apply sum_congr rfl
    intro T hT
    unfold degreeGateIncWeight
    split_ifs <;> simp_all
  rw [hAll]
  by_cases h : e=g
  · subst g
    simp [degreeGateIncDegree,degreeGateTriangleAdj]
  · simp [degreeGateTriangleAdj,h]

theorem degree_gate_row_source_local (e : Edge) (t τ : Offer)
    (he : e∈t.edges) :
    (∑ g∈τ.edges.toFinset, (if g≠e ∧ g∈t.edges then (1:ℝ) else 0)) =
      (if degreeGateAttenuated e t τ then 1 else 0) + (if t=τ then 2 else 0) := by
  classical
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  by_cases ht : t=τ
  · subst τ
    have hF : (t.edges.toFinset.filter fun g=>g≠e ∧ g∈t.edges) = t.edges.toFinset.erase e := by
      ext g
      simp only [mem_filter, List.mem_toFinset,mem_erase]
      tauto
    rw [hF,card_erase_of_mem (List.mem_toFinset.mpr he),degree_gate_offer_card]
    simp [degreeGateAttenuated]
  · simp only [ht,if_false,add_zero]
    by_cases h : degreeGateAttenuated e t τ
    · obtain ⟨_,g,hg,hne,hgτ⟩ := h
      have hEq : (τ.edges.toFinset.filter fun x=>x≠e ∧ x∈t.edges) = {g} := by
        ext x
        simp only [mem_filter,List.mem_toFinset,mem_singleton]
        constructor
        · rintro ⟨hx,_,hxt⟩
          exact degree_gate_affected_unique_child t τ ht _ _ hxt hg hx hgτ
        · rintro rfl
          exact ⟨hgτ,hne,hg⟩
      rw [hEq]
      simp only [card_singleton,Nat.cast_one]
      rw [if_pos ⟨ht,g,hg,hne,hgτ⟩]
    · have hEq : (τ.edges.toFinset.filter fun x=>x≠e ∧ x∈t.edges) = ∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨hxτ,hxe,hxt⟩ := mem_filter.mp hx
        exact h ⟨ht,x,hxt,hxe,List.mem_toFinset.mp hxτ⟩
      simp [hEq,h]

theorem degree_gate_triangle_parent_source (A : Finset Offer) (e : Edge) (τ : Offer)
    (hτ : τ∈A) :
    (∑ t ∈ A.filter (fun t => e∈t.edges), (if degreeGateAttenuated e t τ then (1:ℝ) else 0)) =
      (∑ g ∈ τ.edges.toFinset, degreeGateTriangleAdj A e g) - 2*degreeGateIncWeight τ e := by
  classical
  let B := A.filter (fun t=>e∈t.edges)
  have hlam (g : Edge) :
      (∑ t∈B,if g≠e ∧ g∈t.edges then (1:ℝ) else 0) = degreeGateTriangleAdj A e g := by
    by_cases he : e=g
    · subst g
      simp [degreeGateTriangleAdj]
    · have he' : g≠e := Ne.symm he
      simp only [degreeGateTriangleAdj,he,he',ne_eq,not_false_eq_true,true_and,if_false]
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      simp [B,Finset.filter_filter,and_comm]
  have hSum : (∑ g∈τ.edges.toFinset,degreeGateTriangleAdj A e g) =
      (∑ t∈B,(if degreeGateAttenuated e t τ then (1:ℝ) else 0)) +
        (∑ t∈B,if t=τ then (2:ℝ) else 0) := by
    simp only [←hlam]
    rw [Finset.sum_comm,←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    exact degree_gate_row_source_local e t τ (mem_filter.mp ht).2
  have hδ : (∑ t∈B,if t=τ then (2:ℝ) else 0) = 2*degreeGateIncWeight τ e := by
    rw [Finset.sum_ite_eq']
    simp only [B,mem_filter,hτ,true_and,degreeGateIncWeight]
    split_ifs <;> norm_num
  change (∑ t∈B,_) = _
  rw [hSum,hδ]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
