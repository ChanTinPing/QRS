module

public import BookPrivateCavitySameMStaticTrueDegreeGateMarkedCoefficient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_ancestral_top_order (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (e : Edge) (he : e∈s.graph) :
    let L := degreeGateAncestralBirths s hs e he
    (∀ t∈L,t.c≤e.2) ∧ L.Pairwise (fun a b=>a.c<b.c) := by
  generalize he' : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | h k ih =>
    by_cases h : e=(0,1)
    · subst e
      simp [degreeGateAncestralBirths]
    · let t := degreeGateBirthOf hs e he h
      have ht := degree_gate_birth_of_spec hs e he h
      let f := degreeGateBirthParent t
      have hf := degree_gate_tree_parent_decreases s e t ht.1 ht.2
      have hTop : t.c=e.2 := by
        rcases ht.2 with H|H <;> exact (congrArg Prod.snd H).symm
      have hfk : f.2<k := hf.2.trans_le he'.le
      obtain ⟨hBound,hSort⟩ := ih f.2 hfk f hf.1 rfl
      rw [degreeGateAncestralBirths,dif_neg h]
      change (∀ x∈degreeGateAncestralBirths s hs f hf.1++[t],x.c≤k) ∧
        (degreeGateAncestralBirths s hs f hf.1++[t]).Pairwise _
      constructor
      · intro x hx
        rcases List.mem_append.mp hx with hx|hx
        · exact ((hBound x hx).trans hf.2.le).trans he'.le
        · rw [List.mem_singleton.mp hx,hTop,he']
      · rw [List.pairwise_append]
        refine ⟨hSort,List.pairwise_singleton _ _,?_⟩
        intro a ha b hb
        rw [List.mem_singleton.mp hb,hTop]
        exact (hBound a ha).trans_lt hf.2

theorem degree_gate_earlier_top_prefix {L : List Offer} (hL : L.Pairwise (fun a b=>a.c<b.c))
    (v : ℕ) :
    ∃ k≤L.length, L.filter (fun a=>decide (a.c<v))=L.take k := by
  induction L with
  | nil => exact ⟨0,le_rfl,rfl⟩
  | cons a L ih =>
    obtain ⟨hCompare,hSorted⟩ := List.pairwise_cons.mp hL
    by_cases ha : a.c<v
    · obtain ⟨k,hk,he⟩ := ih hSorted
      exact ⟨k+1,Nat.succ_le_succ hk,by simp [List.filter_cons,ha,he]⟩
    · refine ⟨0,Nat.zero_le _,?_⟩
      have h : ∀ b∈L,¬b.c<v := fun b hb h=>ha ((hCompare b hb).trans h)
      simp [List.filter_cons,ha,List.filter_eq_nil_iff,fun b hb=>Nat.le_of_not_lt (h b hb)]
      exact fun b hb=>Nat.le_of_not_lt (h b hb)

/-- Even if the global birth numbers interleave the two arms in a
host-dependent order, the earlier support is identified by just two
prefix lengths, not by a full interleaving. -/
theorem degree_gate_pair_prior_prefixes (s : DegreeGateCoverChart)
    (hs : DegreeGateTreeChart s) (t u : Offer) (ht : t∈s.roster) (hu : u∈s.roster) (v : ℕ) :
    let A := degreeGateAncestralBirths s hs (degreeGateBirthParent t) (s.live t ht).1
    let B := degreeGateAncestralBirths s hs (degreeGateBirthParent u) (s.live u hu).1
    ∃ j≤A.length,∃ k≤B.length,
      degreeGatePriorBirths (A.toFinset∪B.toFinset) v=(A.take j).toFinset∪(B.take k).toFinset := by
  intro A B
  have hA := (degree_gate_ancestral_top_order s hs _ (s.live t ht).1).2
  have hB := (degree_gate_ancestral_top_order s hs _ (s.live u hu).1).2
  change A.Pairwise (fun a b=>a.c<b.c) at hA
  change B.Pairwise (fun a b=>a.c<b.c) at hB
  obtain ⟨j,hj,hj'⟩ := degree_gate_earlier_top_prefix hA v
  obtain ⟨k,hk,hk'⟩ := degree_gate_earlier_top_prefix hB v
  refine ⟨j,hj,k,hk,?_⟩
  change degreeGatePriorBirths (A.toFinset∪B.toFinset) v=_
  rw [←hj',←hk']
  ext q
  simp [degreeGatePriorBirths,and_or_left,or_and_right]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
