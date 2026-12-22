module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFixedGateColumn
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_weighted_incidence_columns (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (b : Edge→ℝ) (w : Offer→ℝ)
    (hb : ∀ i,0≤b i) (hw₀ : ∀ q,0≤w q) :
    let C := physicalCatalog g T hw
    (∑ i : CutEdge g,∑ q∈C.offers i,w q.1*(b (C.left i q).1+b (C.right i q).1))≤
      3*(∑ q∈T,w q*(∑ j∈q.edges.toFinset,b j)) := by
  intro C
  have hLocal (i : CutEdge g) (q : CutFace T) (hq : q∈C.offers i) :
      b (C.left i q).1+b (C.right i q).1≤∑ j∈q.1.edges.toFinset,b j := by
    have H := degree_gate_physical_triangle_labelled g T hw i q hq
    change q.1.edges.toFinset={i.1,(C.left i q).1,(C.right i q).1} ∧ _ at H
    have h1 : i.1≠(C.left i q).1 := fun h=>H.2.1 (Subtype.ext h)
    have h2 : i.1≠(C.right i q).1 := fun h=>H.2.2.1 (Subtype.ext h)
    have h3 : (C.left i q).1≠(C.right i q).1 := fun h=>H.2.2.2 (Subtype.ext h)
    rw [H.1,sum_insert (by simp [h1,h2]),sum_insert (by simp [h3]),sum_singleton]
    exact le_add_of_nonneg_left (hb _)
  let F (q : Offer) := w q*(∑ j∈q.edges.toFinset,b j)
  have Hi (i : CutEdge g) :
      (∑ q∈C.offers i,w q.1*(b (C.left i q).1+b (C.right i q).1))≤
        ∑ q∈T,if i.1∈q.edges then F q else 0 := by
    refine (sum_le_sum (fun q hq=>mul_le_mul_of_nonneg_left (hLocal i q hq) (hw₀ _))).trans_eq ?_
    change (∑ q∈C.offers i,F q.1)=_
    rw [degree_gate_physical_offer_support_sum g T hw i F,sum_filter]
  refine (sum_le_sum (fun i _=>Hi i)).trans_eq ?_
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro q hq
  rw [univ_eq_attach,sum_attach g.toFinset (fun i=>if i∈q.edges then F q else 0),←sum_filter]
  have hEq : (g.toFinset.filter fun i=>i∈q.edges)=q.edges.toFinset := by
    ext i
    simp only [mem_filter,List.mem_toFinset]
    exact ⟨And.right,fun hi=>⟨eligible_iff_edges.mp (hw q hq) i hi,hi⟩⟩
  rw [hEq,sum_const,nsmul_eq_mul,degree_gate_offer_card]
  norm_num [F]

theorem degree_gate_raw_weighted_column_same (T : Finset Offer) (τ : Offer) (b : Edge→ℝ)
    (hb : ∀ i,0≤b i) (R : ℝ) (hR : 0≤R)
    (hRow : ∀ i,degreeGateIncDegree T i≤R) (B : ℝ) (hB : ∀ i∈τ.edges,b i≤B)
    (A : Finset Edge) (hA : ∀ q∈T, q.edges.toFinset⊆A) :
    (∑ q∈T,if (∃ j∈τ.edges,j∈q.edges) then (∑ j∈q.edges.toFinset,b j) else 0)≤
      3*(∑ i∈A,b i)+3*R*B := by
  simp_rw [←sum_filter]
  have hM (q : Offer) (hq : q∈T.filter (fun q=>∃ j∈τ.edges,j∈q.edges)) :
      (∑ j∈q.edges.toFinset,b j)=∑ i∈A,if i∈q.edges then b i else 0 := by
    rw [←sum_filter]
    have hQ : (A.filter fun i=>i∈q.edges)=q.edges.toFinset := by
      ext i
      simp only [mem_filter,List.mem_toFinset]
      exact ⟨And.right,fun hi=>⟨hA q (mem_filter.mp hq).1 (List.mem_toFinset.mpr hi),hi⟩⟩
    rw [hQ]
  rw [sum_congr rfl hM,sum_comm]
  have hiEq (i : Edge) :
      (∑ q∈T.filter (fun q=>∃ j∈τ.edges,j∈q.edges),if i∈q.edges then b i else 0)=
        ((T.filter (fun q=>i∈q.edges ∧ ∃ j∈τ.edges,j∈q.edges)).card:ℝ)*b i := by
    rw [←sum_filter,filter_filter,sum_const,nsmul_eq_mul]
    have hF : (T.filter fun q=>(∃ j∈τ.edges,j∈q.edges) ∧ i∈q.edges)=
        (T.filter fun q=>i∈q.edges ∧ ∃ j∈τ.edges,j∈q.edges) := by
      ext q
      simp only [mem_filter]
      exact and_congr_right fun _=>and_comm
    rw [hF]
  simp_rw [hiEq]
  have hOne (i : Edge) : ((T.filter (fun q=>i∈q.edges ∧ ∃ j∈τ.edges,j∈q.edges)).card:ℝ)*b i≤
      3*b i+(if i∈τ.edges then R*B else 0) := by
    by_cases hi : i∈τ.edges
    · have H : ((T.filter (fun q=>i∈q.edges ∧ ∃ j∈τ.edges,j∈q.edges)).card:ℝ)≤R := by
        refine (show (_:ℝ)≤degreeGateIncDegree T i from ?_).trans (hRow i)
        unfold degreeGateIncDegree
        exact_mod_cast card_le_card (show (T.filter (fun q=>i∈q.edges ∧ ∃ j∈τ.edges,j∈q.edges))⊆T.filter (fun q=>i∈q.edges) from
          fun q hq=>mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.1⟩)
      rw [ite_eq_left hi]
      exact (mul_le_mul H (hB i hi) (hb i) hR).trans (le_add_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ)≤3) (hb i)))
    · rw [ite_eq_right hi,add_zero]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast degree_gate_fixed_gate_nonspecial_triangle_count T τ i hi) (hb i)
  refine (sum_le_sum fun i _=>hOne i).trans ?_
  rw [sum_add_distrib,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul]
  have hCount : ((A.filter fun i=>i∈τ.edges).card:ℝ)≤3 := by
    exact_mod_cast (card_le_card (show (A.filter (fun i=>i∈τ.edges))⊆τ.edges.toFinset from
      fun i hi=>List.mem_toFinset.mpr (mem_filter.mp hi).2)).trans_eq (degree_gate_offer_card τ)
  have h' := mul_le_mul_of_nonneg_right hCount (show 0≤R*B from by
    obtain ⟨i,hi⟩ : τ.edges.toFinset.Nonempty := by rw [←card_pos,degree_gate_offer_card]; decide
    exact mul_nonneg hR ((hb i).trans (hB i (List.mem_toFinset.mp hi))))
  exact add_le_add_right (h'.trans_eq (by ring)) _

end
end JSP960.BookPrivateCavity
