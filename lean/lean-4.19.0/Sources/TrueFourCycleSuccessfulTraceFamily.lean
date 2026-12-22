module

public import TrueFourCycleSuccessfulTraceSubset
public import BookJointSurvivalPairedCut
@[expose] public section

/-! Splice support from several *successful* true prefix calls without
pretending their actual ancestor clock arrays are independent. Each
small call chooses a physically matching successful source call
for every eligible letter. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.InvocationProgram
noncomputable section

theorem timedBatch_labels_in_successful_family
    {I O C V Z : Type*} [LinearOrder V]
    (A B : O→V→List (Action C O)×Bool) (stamp : C→O→Z)
    (c : C) (d : I→C) (t : V) (xs : List (O×V)) (ys : I→List (O×V))
    (hPass : ∀ j,(timedBatch B (d j) t (ys j)).2=true)
    (hCover : ∀ a∈xs,a.2<t → ∃ j b,b∈ys j ∧ b.2=a.2 ∧
      stamp c a.1=stamp (d j) b.1 ∧ (A a.1 a.2).2=(B b.1 b.2).2 ∧
      invocationCode stamp (A a.1 a.2).1⊆invocationCode stamp (B b.1 b.2).1) :
    (timedBatch A c t xs).2=true ∧
    ∀ z∈invocationCode stamp (timedBatch A c t xs).1,
      ∃ j,z∈invocationCode stamp (timedBatch B (d j) t (ys j)).1 := by
  induction xs with
  | nil => exact ⟨rfl,by simp [invocationCode,timedBatch,invocations]⟩
  | cons p ps ih =>
    obtain ⟨o,v⟩ := p
    obtain ⟨hR,hS⟩ := ih (fun a ha ht => hCover a (List.mem_cons_of_mem _ ha) ht)
    by_cases ht : v<t
    · obtain ⟨j,b,hb,hbv,hTag,hEq,hChild⟩ := hCover (o,v) List.mem_cons_self ht
      have hBT : b.2<t := hbv.trans_lt ht
      obtain ⟨hF,hP,hSub⟩ := successful_timedBatch_child_included B (d j) t (ys j) (hPass j) b hb hBT
      have hA : (A o v).2=false := hEq.trans hF
      have hChild' := hChild.trans (invocationCode_mem_mono stamp hSub)
      have hTag' : stamp c o∈invocationCode stamp (timedBatch B (d j) t (ys j)).1 := by
        rw [hTag]
        have hh : stamp (d j) b.1∈invocationCode stamp [Action.invoke (d j) b.1] := by simp [invocationCode]
        exact invocationCode_mem_mono stamp (fun _ he => (List.mem_singleton.mp he).symm ▸ hP) hh
      refine ⟨?_,?_⟩
      · simp [timedBatch,ht,hA,hR]
      · intro z hz
        simp only [timedBatch,ht,ite_eq_left,hA,Bool.false_eq_true,ite_false,
          invocationCode,invocations_invoke,invocations_append,List.map_cons,List.map_append,
          List.mem_cons,List.mem_append] at hz
        rcases hz with rfl|h|h
        · exact ⟨j,hTag'⟩
        · exact ⟨j,hChild' h⟩
        · exact hS _ h
    · simpa [timedBatch,ht] using And.intro hR hS

theorem timedBatch_labels_lifted_to_timed
    {I O C V Z : Type*} [LinearOrder V]
    (get : O→V) (cat : C→List O) (next : O→C) (stamp : C→O→Z)
    (k : ℕ) (c : C) (d : I→C) (t : V)
    (hPass : ∀ j,(timed get cat next (k+1) (d j) t).2=true)
    (hCover : ∀ a∈cat c,get a<t → ∃ j b,b∈cat (d j) ∧ get b=get a ∧
      stamp c a=stamp (d j) b ∧
      (timed get cat next k (next a) (get a)).2=(timed get cat next k (next b) (get b)).2 ∧
      invocationCode stamp (timed get cat next k (next a) (get a)).1⊆
        invocationCode stamp (timed get cat next k (next b) (get b)).1) :
    (timed get cat next (k+1) c t).2=true ∧
    ∀ z∈invocationCode stamp (timed get cat next (k+1) c t).1,
      ∃ j,z∈invocationCode stamp (timed get cat next (k+1) (d j) t).1 := by
  let run := fun a v => timed get cat next k (next a) v
  have hB := timedBatch_labels_in_successful_family run run stamp c d t
    (ordered get (cat c)) (fun j => ordered get (cat (d j))) hPass ?_
  · simpa only [timed,invocationCode,invocations_append,invocations_readsMap,List.nil_append] using hB
  · intro a ha ht
    have hO := ordered_mem_value get (cat c) a ha
    have hC := fst_mem_of_ordered ha
    obtain ⟨j,b,hb,heb,hStamp,hOK,hSub⟩ := hCover a.1 hC (hO.symm ▸ ht)
    refine ⟨j,(b,get b),?_,heb.trans hO.symm,hStamp,?_⟩
    · apply (List.mergeSort_perm _ _).mem_iff.mpr
      exact List.mem_map.mpr ⟨b,hb,rfl⟩
    · dsimp [run]
      rw [hO]
      exact ⟨hOK,hSub⟩

end
end JSP960.TrueFourCycle
