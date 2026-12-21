module

public import TrueFourCycleIndependentOffNativeBinClockPrice
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMarkOrder
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Saturation of the literal derivative roster. This does not assume
that either orientation occurs in an asymmetric retained length cell. -/
theorem off_true_two_marks_orientation_exists {I : Type*} [DecidableEq I]
    (L : List I) (q r : I) (hq : q ∈ L) (hr : r ∈ L) (hne : q ≠ r) :
    (∃ A, (q,r,A) ∈ degreeGateTwoMarks L) ∨
      (∃ A, (r,q,A) ∈ degreeGateTwoMarks L) := by
  induction L with
  | nil => simp at hq
  | cons a L ih =>
    rcases List.mem_cons.mp hq with hqa|hql
    · subst q
      have hr' : r ∈ L := (List.mem_cons.mp hr).resolve_left (Ne.symm hne)
      have hm : r ∈ (degreeGateOneMarks L).map Prod.fst := by
        rw [degree_gate_one_marks_fst]
        exact hr'
      obtain ⟨⟨u,A⟩,hu,he⟩ := List.mem_map.mp hm
      change u = r at he
      subst u
      exact Or.inl ⟨A, List.mem_append_left _ (List.mem_map.mpr ⟨_,hu,rfl⟩)⟩
    · rcases List.mem_cons.mp hr with hra|hrl
      · subst r
        have hm : q ∈ (degreeGateOneMarks L).map Prod.fst := by
          rw [degree_gate_one_marks_fst]
          exact hql
        obtain ⟨⟨u,A⟩,hu,he⟩ := List.mem_map.mp hm
        change u = q at he
        subst u
        exact Or.inr ⟨A, List.mem_append_left _ (List.mem_map.mpr ⟨_,hu,rfl⟩)⟩
      · rcases ih hql hrl with ⟨A,hA⟩|⟨A,hA⟩
        · exact Or.inl ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨_,hA,rfl⟩)⟩
        · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨_,hA,rfl⟩)⟩

/-- Sum the complete swap orbit before applying the negative trunk kernel. -/
theorem off_swap_union_weight {I : Type*} [DecidableEq I] (E : Equiv.Perm I)
    (A : Finset I) (F : I → ℝ) (hD : Disjoint A (A.map E.toEmbedding))
    (hF : ∀ i ∈ A, F (E i) = F i) :
    (∑ i ∈ A ∪ A.map E.toEmbedding, F i) = 2*(∑ i∈A,F i) := by
  rw [Finset.sum_union hD,Finset.sum_map]
  have hS : (∑ i∈A,F (E.toEmbedding i)) = ∑ i∈A,F i := Finset.sum_congr rfl hF
  rw [hS]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
