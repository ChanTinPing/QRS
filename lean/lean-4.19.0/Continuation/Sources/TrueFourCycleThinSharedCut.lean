module

public import BookPrivateCavitySameMStaticTrueDegreeGateForkTrunk
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy

open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem off_thin_shared_index_of_common_prefix (P A B : DegreeGateWord) {i : ℕ}
    (hi : i < P.length) : DegreeGateSharedIndex (P ++ A) (P ++ B) i := by
  have hA : i < (P ++ A).length := by simp only [List.length_append]; omega
  have hB : i < (P ++ B).length := by simp only [List.length_append]; omega
  refine ⟨hA,hB,?_⟩
  unfold degreeGateAncestorAt
  simp only [List.take_append_of_le_length hi.le, List.getElem_append_left hi]

private theorem off_thin_shared_cut_at_first_mismatch (W V : DegreeGateWord) (k : ℕ)
    (hPrefix : ∀ i < k, DegreeGateSharedIndex W V i)
    (hStop : ¬ DegreeGateSharedIndex W V k) :
    ∀ i, DegreeGateSharedIndex W V i ↔ i < k := by
  intro i
  refine ⟨?_,hPrefix i⟩
  intro hi
  by_contra h
  rcases (le_of_not_gt h).eq_or_lt with hEq | hLt
  · subst i
    exact hStop hi
  · exact hStop (degree_gate_shared_index_mono W V k i hLt hi)

/-- The graft ends its common history at the end of the recorded
prefix if the next offered types differ, including the case where
one arm has already ended. -/
theorem off_thin_shared_cut_distinct_next_type (P A B : DegreeGateWord)
    (hNext : A.head?.map Prod.fst ≠ B.head?.map Prod.fst) :
    ∀ i, DegreeGateSharedIndex (P ++ A) (P ++ B) i ↔ i < P.length := by
  apply off_thin_shared_cut_at_first_mismatch _ _ _
    (fun _ hi => off_thin_shared_index_of_common_prefix P A B hi)
  rintro ⟨hA,hB,hEq⟩
  cases A with
  | nil => simp at hA
  | cons a A =>
    cases B with
    | nil => simp at hB
    | cons b B =>
      have hFirst := congrArg Prod.snd hEq
      simp only [degreeGateAncestorAt, List.getElem_append_right (Nat.le_refl _),
        Nat.sub_self,List.getElem_cons_zero] at hFirst
      exact hNext (by simpa using hFirst)

/-- A common last birth is counted once even when the two arms take
different exits from its face. The defining ancestor key uses its
offer and the preceding word, so the exit only affects later births. -/
theorem off_thin_shared_cut_distinct_last_exits (P A B : DegreeGateWord)
    (σ : Offer) (e f : Edge) (he : e ≠ f) :
    ∀ i, DegreeGateSharedIndex (P ++ (σ,e)::A) (P ++ (σ,f)::B) i ↔
      i < P.length + 1 := by
  apply off_thin_shared_cut_at_first_mismatch
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact off_thin_shared_index_of_common_prefix _ _ _ h
    · have hA : P.length < (P ++ (σ,e)::A).length := by simp
      have hB : P.length < (P ++ (σ,f)::B).length := by simp
      refine ⟨hA,hB,?_⟩
      simp [degreeGateAncestorAt,List.take_append_of_le_length,
        List.getElem_append_right (Nat.le_refl _)]
  · rintro ⟨hA,hB,hEq⟩
    have hPrefix := congrArg Prod.fst hEq
    change (P ++ (σ,e)::A).take (P.length+1) =
      (P ++ (σ,f)::B).take (P.length+1) at hPrefix
    have hL : (P ++ (σ,e)::A).take (P.length+1) = P ++ [(σ,e)] := by
      rw [show P ++ (σ,e)::A = (P ++ [(σ,e)]) ++ A by simp [List.append_assoc]]
      exact List.take_append_of_le_length (by simp) |>.trans (by simp)
    have hR : (P ++ (σ,f)::B).take (P.length+1) = P ++ [(σ,f)] := by
      rw [show P ++ (σ,f)::B = (P ++ [(σ,f)]) ++ B by simp [List.append_assoc]]
      exact List.take_append_of_le_length (by simp) |>.trans (by simp)
    rw [hL,hR] at hPrefix
    exact he (by simpa using hPrefix)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
