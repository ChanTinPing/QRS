module

public import BookPrivateCavityBFLForwardSideBalance
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

/-- The genuine fan core is a path in the link at the pinned hub.
Only the two endpoint gates are outside that link. -/
theorem ForwardSideFan.host_tests_iff_link_path {k : ℕ} (F : ForwardSideFan k)
    (g : Graph) (f : ℕ → ℕ) :
    (∀ e∈F.edges,canonicalEdge (f e.1) (f e.2) ∈ g) ↔
      (∀ i, canonicalEdge (f F.hub) (f (F.label i)) ∈ g) ∧
      (∀ i, canonicalEdge (f (F.predecessor i)) (f (F.label i)) ∈ g) ∧
      canonicalEdge (f (F.label (Fin.last k))) (f F.right) ∈ g := by
  have hK (a b : ℕ) : canonicalEdge (f (edge a b).1) (f (edge a b).2) =
      canonicalEdge (f a) (f b) := by
    by_cases h : a ≤ b
    · simp [edge,min_eq_left h,max_eq_right h]
    · simp [edge,min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h)]
      unfold canonicalEdge
      rw [min_comm,max_comm]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i
      have he : F.spoke i ∈ F.edges := Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      have hh := h _ he
      rw [ForwardSideFan.spoke,hK] at hh
      exact hh
    · intro i
      have he : F.incoming i ∈ F.edges := Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      have hh := h _ he
      rw [ForwardSideFan.incoming,hK] at hh
      exact hh
    · have he : F.final ∈ F.edges := Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have hh := h _ he
      rw [ForwardSideFan.final,hK] at hh
      exact hh
  · rintro ⟨hSp,hIn,hR⟩ e he
    rcases Finset.mem_union.mp he with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        rw [ForwardSideFan.spoke,hK]
        exact hSp i
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        rw [ForwardSideFan.incoming,hK]
        exact hIn i
    · obtain rfl := Finset.mem_singleton.mp h
      rw [ForwardSideFan.final,hK]
      exact hR

end JSP960.BookPrivateCavity

