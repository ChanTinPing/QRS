module

public import TrueFourCycleForwardRows
public import TrueFourCycleForwardFork
@[expose] public section

/-! The actual two-discrepancy ancestry forest gives the fixed-label
forward pair requests. Removing either tagged copy of the resampled
pivot is a seed operation. Every retained common mark has a witnessed
earlier physical focus, not merely an intersecting vertex label. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section
variable {E : Type*} [DecidableEq E]

def chosenForwardOrdinals (H : Finset E) (L : List (SharedDeleteMark E))
    (i j : Fin (actualActiveDeleteTrace (H,H) L).length) :
    Finset (Fin (actualActiveDeleteTrace (H,H) L).length) :=
  (actualActiveAncestry H L i).toFinset ∪ (actualActiveAncestry H L j).toFinset

def chosenCommonForwardOrdinals (H : Finset E) (L : List (SharedDeleteMark E))
    (i j : Fin (actualActiveDeleteTrace (H,H) L).length) :
    Finset (Fin (actualActiveDeleteTrace (H,H) L).length) :=
  (chosenForwardOrdinals H L i j).filter fun a =>
    ((actualActiveDeleteTrace (H,H) L).get a).onLeft =
      ((actualActiveDeleteTrace (H,H) L).get a).onRight

theorem active_ordinal_parent_mem_ancestry (H : Finset E) (L : List (SharedDeleteMark E))
    {a b : Fin (actualActiveDeleteTrace (H,H) L).length}
    (h : actualActiveParent H L a=some b) :
    b∈actualActiveAncestry H L a := by
  rw [actualActiveAncestry,h]
  exact List.mem_append_left _ (actual_active_ancestry_contains_self H L b)

theorem chosen_forward_parent_closed (H : Finset E) (L : List (SharedDeleteMark E))
    (i j : Fin (actualActiveDeleteTrace (H,H) L).length)
    {a b : Fin (actualActiveDeleteTrace (H,H) L).length}
    (ha : a∈chosenForwardOrdinals H L i j)
    (h : actualActiveParent H L a=some b) :
    b∈chosenForwardOrdinals H L i j := by
  have hb := active_ordinal_parent_mem_ancestry H L h
  rcases Finset.mem_union.mp ha with hi|hj
  · exact Finset.mem_union_left _ (List.mem_toFinset.mpr
      ((actualActiveAncestry_prefix_at_shared_mark H L _ _ (List.mem_toFinset.mp hi)).subset hb))
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
      ((actualActiveAncestry_prefix_at_shared_mark H L _ _ (List.mem_toFinset.mp hj)).subset hb))

theorem chosen_forward_common_has_earlier_seed_or_mark
    (H S : Finset E) (L : List (SharedDeleteMark E))
    (i j : Fin (actualActiveDeleteTrace (H,H) L).length)
    (hSeed : ∀ a : Fin (actualActiveDeleteTrace (H,H) L).length,
      ((actualActiveDeleteTrace (H,H) L).get a).onLeft ≠
        ((actualActiveDeleteTrace (H,H) L).get a).onRight →
      ((actualActiveDeleteTrace (H,H) L).get a).faces⊆S) :
    ∀ a∈chosenCommonForwardOrdinals H L i j,
      ∃ e∈((actualActiveDeleteTrace (H,H) L).get a).faces,
        e∈S ∨ ∃ b∈chosenCommonForwardOrdinals H L i j,b<a ∧
          e∈((actualActiveDeleteTrace (H,H) L).get b).faces := by
  intro a ha
  obtain ⟨hA,hFlags⟩ := Finset.mem_filter.mp ha
  have hSome : actualActiveParent H L a≠none := fun hf =>
    ((actual_active_parent_root_iff H L a).mp hf) hFlags
  cases h : actualActiveParent H L a with
  | none => exact (hSome h).elim
  | some b =>
    obtain ⟨hBefore,hMeet⟩ := actual_active_parent_certificate H L a b h
    have hB := chosen_forward_parent_closed H L i j hA h
    obtain ⟨e,he⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hMeet
    obtain ⟨heB,heA⟩ := Finset.mem_inter.mp he
    let hBflags (w : Fin (actualActiveDeleteTrace (H,H) L).length) :=
      ((actualActiveDeleteTrace (H,H) L).get w).onLeft =
        ((actualActiveDeleteTrace (H,H) L).get w).onRight
    by_cases hEq : hBflags b
    · exact ⟨e,heA,Or.inr ⟨b,Finset.mem_filter.mpr ⟨hB,hEq⟩,hBefore,heB⟩⟩
    · exact ⟨e,heA,Or.inl (hSeed b hEq heB)⟩

end
end JSP960.TrueFourCycle
