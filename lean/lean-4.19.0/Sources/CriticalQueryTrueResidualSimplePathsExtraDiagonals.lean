module

public import CriticalQueryTrueResidualSimplePathsSeedEdgePin
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The potentially inert anchor xz does not create a triangle in the
seed diagram. The two genuinely extra diagonals, which would break
initial host agreement, exclude at most 2B² seeds. -/
theorem residual_simple_seed_extra_diagonal_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z : V) (hxz : x≠z) (B : ℕ)
    (hB : ∀ u v,u≠v → (hostHits G u (neighbors G v)).card≤B) :
    ((residualSimpleThreeSeedRoster G x z).filter
      (fun q=>G.Adj x q.1 ∨ G.Adj z q.2)).card≤2*B^2 := by
  let Q := residualSimpleThreeSeedRoster G x z
  let C := hostHits G x (neighbors G z)
  let F := fun v=>Q.filter (fun q=>q.1=v)
  let S := fun v=>Q.filter (fun q=>q.2=v)
  have hC : C.card≤B := hB x z hxz
  have hSub : Q.filter (fun q=>G.Adj x q.1 ∨ G.Adj z q.2)⊆C.biUnion F ∪ C.biUnion S := by
    intro q h
    obtain ⟨hq,hBad⟩ := mem_filter.mp h
    obtain ⟨_,_,hZ,_,hX⟩ := (residual_simple_seed_membership_edges G x z q).mp hq
    rw [mem_union]
    rcases hBad with h|h
    · exact Or.inl (mem_biUnion.mpr ⟨q.1,by
        simp only [C,neighbors,hostHits,mem_filter,mem_univ,true_and]
        exact ⟨hZ,h⟩,mem_filter.mpr ⟨hq,rfl⟩⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨q.2,by
        simp only [C,neighbors,hostHits,mem_filter,mem_univ,true_and]
        exact ⟨h,hX.symm⟩,mem_filter.mpr ⟨hq,rfl⟩⟩)
  have hF : (C.biUnion F).card≤B^2 := by
    refine card_biUnion_le.trans ?_
    have h := sum_le_sum (s:=C) (fun u _=>residual_simple_seed_first_pin G x z u B (fun a=>hB a x))
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at h
    exact h.trans (by rw [pow_two]; exact Nat.mul_le_mul_right B hC)
  have hS : (C.biUnion S).card≤B^2 := by
    refine card_biUnion_le.trans ?_
    have h := sum_le_sum (s:=C) (fun u _=>residual_simple_seed_second_pin G x z u B (fun a=>hB a z))
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at h
    exact h.trans (by rw [pow_two]; exact Nat.mul_le_mul_right B hC)
  have h := (card_le_card hSub).trans (card_union_le ..)
  change (Q.filter (fun q=>G.Adj x q.1 ∨ G.Adj z q.2)).card≤_
  omega

end
end JSP960.CriticalQuery.FixedSample

