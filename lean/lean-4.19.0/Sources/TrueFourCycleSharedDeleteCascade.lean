module

public import TrueFourCycleHostEdits
@[expose] public section

/-! A priority resampling can be run on one list with two exceptional
enabled flags. This deterministic part records only differing actual
acceptances. At a common mark a differing acceptance must read an
already different edge, not merely a nearby potential triangle. -/
namespace JSP960.TrueFourCycle
noncomputable section
variable {E : Type*} [DecidableEq E]

structure SharedDeleteMark (E : Type*) where
  faces : Finset E
  onLeft : Bool
  onRight : Bool

def acceptLeft (P : Finset E) (T : SharedDeleteMark E) : Bool :=
  T.onLeft && decide (T.faces ⊆ P)

def acceptRight (P : Finset E) (T : SharedDeleteMark E) : Bool :=
  T.onRight && decide (T.faces ⊆ P)

def commonDeleteStep (G : Finset E × Finset E) (T : SharedDeleteMark E) :
    Finset E × Finset E :=
  (if acceptLeft G.1 T then G.1\T.faces else G.1,
   if acceptRight G.2 T then G.2\T.faces else G.2)

def actualDeleteDifference (G : Finset E × Finset E) : Finset E :=
  (G.1\G.2) ∪ (G.2\G.1)

theorem common_acceptance_diff_reads_a_different_edge (G : Finset E × Finset E)
    (T : SharedDeleteMark E) (hSame : T.onLeft=T.onRight)
    (hAct : acceptLeft G.1 T ≠ acceptRight G.2 T) :
    ∃ e ∈ T.faces, e ∈ actualDeleteDifference G := by
  by_contra! hN
  have hSub : T.faces ⊆ G.1 ↔ T.faces ⊆ G.2 := by
    constructor
    · intro h e he
      by_contra hn
      exact hN e he (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h he,hn⟩))
    · intro h e he
      by_contra hn
      exact hN e he (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h he,hn⟩))
  exact hAct (by simp [acceptLeft,acceptRight,hSame,hSub])

theorem true_delete_difference_grows_only_at_active_marks
    (G : Finset E × Finset E) (T : SharedDeleteMark E) :
    actualDeleteDifference (commonDeleteStep G T) ⊆
      actualDeleteDifference G ∪ (if acceptLeft G.1 T ≠ acceptRight G.2 T then T.faces else ∅) := by
  intro e he
  cases h₁ : acceptLeft G.1 T <;> cases h₂ : acceptRight G.2 T <;>
    simp only [commonDeleteStep,h₁,h₂,Bool.false_eq_true,ite_false,ite_true,
      actualDeleteDifference,Finset.mem_union,Finset.mem_sdiff,not_false_eq_true,not_true_eq_false,
      ne_eq,Finset.notMem_empty,or_false] at he ⊢ <;> tauto

def actualActiveDeleteTrace : (Finset E × Finset E) → List (SharedDeleteMark E) →
    List (SharedDeleteMark E)
  | _, [] => []
  | G,T::Ts =>
    let rest := actualActiveDeleteTrace (commonDeleteStep G T) Ts
    if acceptLeft G.1 T ≠ acceptRight G.2 T then T::rest else rest

def usedDeleteFaces (Ts : List (SharedDeleteMark E)) : Finset E :=
  Ts.foldl (fun F T => F ∪ T.faces) ∅

theorem usedDeleteFaces_cons (T : SharedDeleteMark E) (Ts : List (SharedDeleteMark E)) :
    usedDeleteFaces (T::Ts)=T.faces ∪ usedDeleteFaces Ts := by
  have aux (S : Finset E) : List.foldl (fun F (T : SharedDeleteMark E) => F ∪ T.faces) S Ts =
      S ∪ usedDeleteFaces Ts := by
    induction Ts generalizing S with
    | nil => simp [usedDeleteFaces]
    | cons A Ts ih =>
      simp only [List.foldl_cons]
      have hT : usedDeleteFaces (A::Ts) = List.foldl (fun F (T : SharedDeleteMark E) =>
          F ∪ T.faces) A.faces Ts := by simp only [usedDeleteFaces,List.foldl_cons,Finset.empty_union]
      rw [ih,hT,ih,Finset.union_assoc]
  simp only [usedDeleteFaces,List.foldl_cons,Finset.empty_union] at aux ⊢
  exact aux T.faces

theorem true_final_difference_in_discrepant_union (G : Finset E × Finset E)
    (Ts : List (SharedDeleteMark E)) :
    actualDeleteDifference (Ts.foldl commonDeleteStep G) ⊆
      actualDeleteDifference G ∪ usedDeleteFaces (actualActiveDeleteTrace G Ts) := by
  induction Ts generalizing G with
  | nil => simp [actualActiveDeleteTrace,usedDeleteFaces]
  | cons T Ts ih =>
    refine (ih (commonDeleteStep G T)).trans ?_
    have hOne := true_delete_difference_grows_only_at_active_marks G T
    by_cases hA : acceptLeft G.1 T ≠ acceptRight G.2 T
    · have hOne' : actualDeleteDifference (commonDeleteStep G T) ⊆ actualDeleteDifference G ∪ T.faces := by
        simpa [hA] using hOne
      simp only [actualActiveDeleteTrace,ite_eq_left hA,usedDeleteFaces_cons]
      rw [←Finset.union_assoc]
      exact Finset.union_subset_union_left hOne'
    · simp only [actualActiveDeleteTrace,ite_eq_right hA]
      exact Finset.union_subset_union_left (by simpa [hA] using hOne)

theorem usedDeleteFaces_card_le (Ts : List (SharedDeleteMark E)) (b : ℕ)
    (hB : ∀ T ∈ Ts,T.faces.card≤b) : (usedDeleteFaces Ts).card ≤ b*Ts.length := by
  induction Ts with
  | nil => simp [usedDeleteFaces]
  | cons T Ts ih =>
    rw [usedDeleteFaces_cons,List.length_cons,Nat.mul_succ]
    have h := (Finset.card_union_le T.faces (usedDeleteFaces Ts)).trans
      (Nat.add_le_add (hB T List.mem_cons_self)
        (ih (fun U hU => hB U (List.mem_cons_of_mem _ hU))))
    exact h.trans_eq (Nat.add_comm _ _)

theorem actualActiveDeleteTrace_sublist (G : Finset E × Finset E)
    (Ts : List (SharedDeleteMark E)) : List.Sublist (actualActiveDeleteTrace G Ts) Ts := by
  induction Ts generalizing G with
  | nil => rfl
  | cons T Ts ih =>
    unfold actualActiveDeleteTrace
    split
    · exact (ih _).cons_cons T
    · exact (ih _).cons T

theorem true_discrepant_schedule_card_bound (H : Finset E)
    (Ts : List (SharedDeleteMark E)) (b : ℕ) (hB : ∀ T ∈ Ts,T.faces.card≤b) :
    (actualDeleteDifference (Ts.foldl commonDeleteStep (H,H))).card ≤
      b*(actualActiveDeleteTrace (H,H) Ts).length := by
  have h := Finset.card_le_card (true_final_difference_in_discrepant_union (H,H) Ts)
  simp only [actualDeleteDifference,Finset.sdiff_self,Finset.empty_union] at h
  change (actualDeleteDifference (Ts.foldl commonDeleteStep (H,H))).card ≤ _
  exact h.trans (usedDeleteFaces_card_le _ b (fun T hT => hB T ((actualActiveDeleteTrace_sublist (H,H) Ts).subset hT)))

end
end JSP960.TrueFourCycle

