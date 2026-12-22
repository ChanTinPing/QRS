module

public import TrueFourCyclePreplantedActualStop
public import TrueFourCycleNativeConeDirectedGate
@[expose] public section

/-! A cone over a rim cycle is 2-sparse. Orient its rim forward
including the closing last-to-first edge; the rim and spokes
each charge at most one edge to each retained rim vertex. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

private theorem cone_induced_edge_endpoints
    {U : Finset ℕ} {E : Finset Edge} {x y : ℕ}
    (h : edge x y ∈ within U E) : x∈U ∧ y∈U := by
  rcases le_total x y with hxy|hyx
  · rw [edge_of_le hxy] at h
    exact (Finset.mem_filter.mp h).2
  · rw [edge_comm,edge_of_le hyx] at h
    exact ⟨(Finset.mem_filter.mp h).2.2,(Finset.mem_filter.mp h).2.1⟩

theorem preplanted_long_cone_is_two_sparse {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ) (U : Finset ℕ) :
    (within U (conePathCore v xs)).card≤2*U.card := by
  classical
  let tail := (Finset.univ : Finset (Fin (L+1))).filter (fun i=>xs i∈U)
  let rim (i : Fin (L+1)) : Edge :=
    if h : i.val<L then coneRim xs ⟨i.val,h⟩ else conePathClosure xs
  let S := U.image (edge v)
  let R := tail.image rim
  have hTail : tail.card≤U.card := Finset.card_le_card_of_injOn xs
    (fun i hi=>(Finset.mem_filter.mp hi).2) (fun _ _ _ _ h=>xs.injective h)
  have hSub : within U (conePathCore v xs)⊆S∪R := by
    intro f hf
    have hCore := (Finset.mem_filter.mp hf).1
    unfold conePathCore at hCore
    rcases Finset.mem_insert.mp hCore with rfl|hRest
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨Fin.last L,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · exact (cone_induced_edge_endpoints hf).2
      · simp [rim,Fin.val_last]
    · rcases Finset.mem_union.mp hRest with hS|hR
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨xs i,(cone_induced_edge_endpoints hf).2,rfl⟩)
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hR
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨i.castSucc,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(cone_induced_edge_endpoints hf).1⟩,?_⟩
        unfold rim
        rw [dite_eq_left (show i.castSucc.val<L from i.isLt)]
        rfl
  calc
    _ ≤ (S∪R).card := Finset.card_le_card hSub
    _ ≤ S.card+R.card := Finset.card_union_le _ _
    _ ≤ U.card+U.card := Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans hTail)
    _ = _ := by omega

end
end JSP960.TrueFourCycle

