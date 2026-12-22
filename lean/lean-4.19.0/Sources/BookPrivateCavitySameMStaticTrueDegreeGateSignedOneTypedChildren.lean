module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalWeightedColumn
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_one_typed_children (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T) (b : CutEdge g→ℝ) (R B : ℝ)
    (hR : 0≤R) (hB : ∀ i : CutEdge g,i.1∈τ.1.edges→b i≤B) (hb : ∀ i,0≤b i)
    (hRow : ∀ i : CutEdge g,((physicalCatalog g T hw).offers i).card≤R) :
    let C := physicalCatalog g T hw
    let S := fun (i : CutEdge g) (q : CutFace T)=>b (C.left i q)+b (C.right i q)
    let k := fun (i : CutEdge g) (q : CutFace T)=>if degreeGateAttenuated i.1 q.1 τ.1 then (1:ℝ) else 0
    (∑ i,∑ q∈C.offers i,S i q)≤3*R*(∑ i,b i) ∧
      (∑ i,∑ q∈C.offers i,k i q*S i q)≤9*(∑ i,b i)+9*R*B := by
  intro C S k
  let d (i : Edge) := if h : i∈g.toFinset then b ⟨i,h⟩ else 0
  have hdi (i : CutEdge g) : d i.1=b i := by unfold d; rw [dite_eq_left i.2]
  have hd (i : Edge) : 0≤d i := by unfold d; split_ifs <;> simp [hb]
  let w (q : Offer) : ℝ := if ∃ j∈τ.1.edges,j∈q.edges then 1 else 0
  have hw0 (q : Offer) : 0≤w q := by dsimp [w]; split_ifs <;> norm_num
  have hk (i : CutEdge g) (q : CutFace T) : k i q≤w q.1 := by
    dsimp [k,w]
    split_ifs with h1 h2 h2
    · norm_num
    · rcases h1 with ⟨_,j,hq',_,hτ'⟩
      exact False.elim (h2 ⟨j,hτ',hq'⟩)
    all_goals norm_num
  have hSub (q : Offer) (hq : q∈T) : q.edges.toFinset⊆g.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (eligible_iff_edges.mp (hw q hq) i (List.mem_toFinset.mp hi))
  have hDegree (i : Edge) : degreeGateIncDegree T i≤R := by
    by_cases hi : i∈g.toFinset
    · let j : CutEdge g:=⟨i,hi⟩
      have h := hRow j
      rwa [degree_gate_physical_offer_support_card g T hw j] at h
    · have hE : (T.filter (fun q=>i∈q.edges))=∅ := by
        ext q
        simp only [mem_filter,notMem_empty,iff_false]
        intro hq
        exact hi (hSub q hq.1 (List.mem_toFinset.mpr hq.2))
      simp [degreeGateIncDegree,hE,hR]
  have hBd (i : Edge) (hi : i∈τ.1.edges) : d i≤B := by
    have hg := hSub τ.1 τ.2 (List.mem_toFinset.mpr hi)
    unfold d
    rw [dite_eq_left hg]
    exact hB ⟨i,hg⟩ hi
  have hSum : (∑ i∈g.toFinset,d i)=∑ i,b i := by
    rw [univ_eq_attach]
    simp_rw [←hdi]
    exact (sum_attach g.toFinset d).symm
  refine ⟨?_,?_⟩
  · have h1 := degree_gate_physical_weighted_incidence_columns g T hw d (fun _=>1) hd (fun _=>by norm_num)
    simp only [one_mul,hdi] at h1
    refine h1.trans ?_
    have H : (∑ q∈T,∑ j∈q.edges.toFinset,d j)≤R*(∑ i∈g.toFinset,d i) := by
      have hEq (q : Offer) (hq : q∈T) : (∑ j∈q.edges.toFinset,d j)=∑ i∈g.toFinset,if i∈q.edges then d i else 0 := by
        rw [←sum_filter]
        have hQ : (g.toFinset.filter fun i=>i∈q.edges)=q.edges.toFinset := by
          ext i; simp only [mem_filter,List.mem_toFinset]
          exact ⟨And.right,fun hi=>⟨List.mem_toFinset.mp (hSub q hq (List.mem_toFinset.mpr hi)),hi⟩⟩
        rw [hQ]
      rw [sum_congr rfl hEq,sum_comm,mul_sum]
      apply sum_le_sum
      intro i _
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hDegree i) (hd i)
    rw [hSum] at H
    exact (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤3)).trans_eq (by ring)
  · have h1 := degree_gate_physical_weighted_incidence_columns g T hw d w hd hw0
    change (∑ i : CutEdge g,∑ q∈C.offers i,w q.1*(d (C.left i q).1+d (C.right i q).1))≤_ at h1
    simp_rw [hdi] at h1
    have h2 := degree_gate_raw_weighted_column_same T τ.1 d hd R hR hDegree B hBd g.toFinset hSub
    rw [hSum] at h2
    have hW (q : Offer) : w q*(∑ j∈q.edges.toFinset,d j)=
      if (∃ j∈τ.1.edges,j∈q.edges) then (∑ j∈q.edges.toFinset,d j) else 0 := by
      dsimp [w]; split_ifs <;> simp
    simp_rw [hW] at h1
    refine (sum_le_sum (fun i _=>sum_le_sum (fun q _=>mul_le_mul_of_nonneg_right (hk i q) (add_nonneg (hb _) (hb _))))).trans ?_
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤3)).trans_eq (by ring))

end
end JSP960.BookPrivateCavity
