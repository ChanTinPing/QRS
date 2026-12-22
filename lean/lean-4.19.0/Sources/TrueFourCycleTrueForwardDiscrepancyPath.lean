module

public import TrueFourCycleSharedDeleteCascade
@[expose] public section

/-! Every final discrepant edge has a genuinely active chronological
ancestry from a switched flag. Repeated potential but unaccepted
marks are not accepted as witness nodes. -/
namespace JSP960.TrueFourCycle
noncomputable section
variable {E : Type*} [DecidableEq E]

theorem actualActiveDeleteTrace_append (G : Finset E × Finset E)
    (P Q : List (SharedDeleteMark E)) :
    actualActiveDeleteTrace G (P++Q) =
      actualActiveDeleteTrace G P ++ actualActiveDeleteTrace (P.foldl commonDeleteStep G) Q := by
  induction P generalizing G with
  | nil => rfl
  | cons T P ih =>
    simp only [List.cons_append,actualActiveDeleteTrace,List.foldl_cons,ih]
    split <;> simp only [List.cons_append]

inductive ForwardDiscrepantPath : List (SharedDeleteMark E) → Finset E → Prop
  | start (T : SharedDeleteMark E) (h : T.onLeft ≠ T.onRight) :
      ForwardDiscrepantPath [T] T.faces
  | next {P : List (SharedDeleteMark E)} {F : Finset E} (T : SharedDeleteMark E)
      (hP : ForwardDiscrepantPath P F) (hContact : ¬Disjoint F T.faces) :
      ForwardDiscrepantPath (P++[T]) T.faces

theorem actual_forward_path_of_final_discrepancy (H : Finset E) (ls : List (SharedDeleteMark E))
    (e : E) (he : e∈actualDeleteDifference (ls.foldl commonDeleteStep (H,H))) :
    ∃ P F, List.Sublist P (actualActiveDeleteTrace (H,H) ls) ∧ ForwardDiscrepantPath P F ∧ e∈F := by
  induction ls using List.reverseRecOn generalizing e with
  | nil => simp [actualDeleteDifference] at he
  | append_singleton ls T ih =>
    let prev := ls.foldl commonDeleteStep (H,H)
    have hFold : (ls++[T]).foldl commonDeleteStep (H,H) = commonDeleteStep prev T := by
      simp [List.foldl_append,prev]
    rw [hFold] at he
    by_cases hOld : e∈actualDeleteDifference prev
    · obtain ⟨P,F,hS,hP,hF⟩ := ih e hOld
      refine ⟨P,F,?_,hP,hF⟩
      rw [actualActiveDeleteTrace_append]
      exact hS.trans (List.sublist_append_left _ _)
    · have hn := true_delete_difference_grows_only_at_active_marks prev T he
      have hNow := (Finset.mem_union.mp hn).resolve_left hOld
      have hAct : acceptLeft prev.1 T ≠ acceptRight prev.2 T := by
        by_contra hn
        simp [hn] at hNow
      have heT : e∈T.faces := by simpa [hAct] using hNow
      have hConvenient : actualActiveDeleteTrace (H,H) (ls++[T]) =
          actualActiveDeleteTrace (H,H) ls ++ [T] := by
        rw [actualActiveDeleteTrace_append]
        simp [prev,actualActiveDeleteTrace,hAct]
      by_cases hPivot : T.onLeft ≠ T.onRight
      · exact ⟨[T],T.faces,hConvenient.symm ▸ List.sublist_append_right _ _,
          ForwardDiscrepantPath.start T hPivot,heT⟩
      · have hSame : T.onLeft = T.onRight := not_not.mp hPivot
        obtain ⟨w,hw,hw'⟩ := common_acceptance_diff_reads_a_different_edge prev T hSame hAct
        obtain ⟨P,F,hSub,hP,hW⟩ := ih w hw'
        have hC : ¬Disjoint F T.faces := fun h => Finset.disjoint_left.mp h hW hw
        refine ⟨P++[T],T.faces,?_,ForwardDiscrepantPath.next T hP hC,heT⟩
        rw [hConvenient]
        exact hSub.append (List.Sublist.refl _)

theorem common_active_delete_two_live_resources (G : Finset E × Finset E)
    (T : SharedDeleteMark E) (hSame : T.onLeft=T.onRight) (hSize : T.faces.card=3)
    (hAct : acceptLeft G.1 T ≠ acceptRight G.2 T) :
    ∃ e∈T.faces, e∈actualDeleteDifference G ∧
      (T.faces\{e}).card=2 ∧
      ((acceptLeft G.1 T=true ∧ T.faces\{e}⊆G.1) ∨
        (acceptRight G.2 T=true ∧ T.faces\{e}⊆G.2)) := by
  obtain ⟨e,he,hD⟩ := common_acceptance_diff_reads_a_different_edge G T hSame hAct
  have h2 : (T.faces\{e}).card=2 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he),hSize,Finset.card_singleton]
  refine ⟨e,he,hD,h2,?_⟩
  cases hL : acceptLeft G.1 T
  · have hR : acceptRight G.2 T=true := by
      cases hh : acceptRight G.2 T <;> simp_all
    have hLive : T.faces⊆G.2 := by by_contra hn; simp [acceptRight,hn] at hR
    exact Or.inr ⟨hR,Finset.sdiff_subset.trans hLive⟩
  · have hLive : T.faces⊆G.1 := by by_contra hn; simp [acceptLeft,hn] at hL
    exact Or.inl ⟨rfl,Finset.sdiff_subset.trans hLive⟩

end
end JSP960.TrueFourCycle

