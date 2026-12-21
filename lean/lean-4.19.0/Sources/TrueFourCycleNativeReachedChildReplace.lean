module

public import TrueFourCycleNativeRootTrimWords
@[expose] public section

/-! The root result can be rewritten using replacement child values
only at actually invoked candidates. Irrelevant child values after the
first killer are not assumed known or conditionally independent. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section
variable {O C V : Type*} [LinearOrder V]

theorem timedBatch_bit_iff_all_eligible_rejected
    (A : O→V→List (Action C O)×Bool) (c : C) (t : V) (xs : List (O×V)) :
    (timedBatch A c t xs).2=true ↔ ∀ z∈xs,z.2<t → (A z.1 z.2).2=false := by
  induction xs with
  | nil => simp [timedBatch]
  | cons z zs ih =>
    obtain ⟨o,v⟩ := z
    by_cases ht : v<t
    · cases hA : (A o v).2 <;>
        simp [timedBatch,ht,hA,List.forall_mem_cons,ih]
    · simp [timedBatch,ht,List.forall_mem_cons,ih]

theorem timedBatch_replacement_at_reached
    (A B : O→V→List (Action C O)×Bool) (c : C) (t : V) (xs : List (O×V))
    (h : ∀ z∈xs,z.2<t → Action.invoke c z.1∈(timedBatch A c t xs).1 →
      (B z.1 z.2).2=(A z.1 z.2).2) :
    (timedBatch B c t xs).2=(timedBatch A c t xs).2 := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨o,v⟩ := z
    by_cases ht : v<t
    · have hHead : Action.invoke c o∈(timedBatch A c t ((o,v)::zs)).1 := by
        cases hA : (A o v).2 <;> simp [timedBatch,ht,hA]
      have hB := h (o,v) List.mem_cons_self ht hHead
      cases ha : (A o v).2
      · have hB' : (B o v).2=false := hB.trans ha
        simp only [timedBatch,ht,if_true,ha,hB',Bool.false_eq_true,if_false]
        apply ih
        intro z hz ht₀ hzI
        apply h z (List.mem_cons_of_mem _ hz) ht₀
        simp only [timedBatch,ht,if_true,ha,Bool.false_eq_true,if_false]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ hzI)
      · simp [timedBatch,ht,ha,hB]
    · simp only [timedBatch,ht,if_false]
      apply ih
      intro z hz ht₀ hzI
      exact h z (List.mem_cons_of_mem _ hz) ht₀ (by simpa only [timedBatch,ht,if_false] using hzI)

theorem timedBatch_replacement_split
    (A B : O→V→List (Action C O)×Bool) (c : C) (t : V) (xs : List (O×V))
    (isCore : O→Bool)
    (h : ∀ z∈xs,z.2<t → Action.invoke c z.1∈(timedBatch A c t xs).1 →
      (B z.1 z.2).2=(A z.1 z.2).2) :
    (timedBatch A c t xs).2=true ↔
      (timedBatch B c t (xs.filter (fun z=>isCore z.1))).2=true ∧
      (timedBatch B c t (xs.filter (fun z=> !(isCore z.1)))).2=true := by
  rw [←timedBatch_replacement_at_reached A B c t xs h]
  simp only [timedBatch_bit_iff_all_eligible_rejected,List.mem_filter,Bool.not_eq_true]
  constructor
  · intro h
    exact ⟨fun _ hz=>h _ hz.1,fun _ hz=>h _ hz.1⟩
  · rintro ⟨hP,hN⟩ z hz ht
    cases he : isCore z.1
    · exact hN z ⟨hz,by simp [he]⟩ ht
    · exact hP z ⟨hz,he⟩ ht


theorem timedBatch_replacement_at_captured
    (A B : O→V→List (Action C O)×Bool) (c : C) (t : V) (xs : List (O×V))
    (h : ∀ z∈xs,z.2<t → (Action.invoke c z.1::(A z.1 z.2).1) <+ (timedBatch A c t xs).1 →
      (B z.1 z.2).2=(A z.1 z.2).2) :
    (timedBatch B c t xs).2=(timedBatch A c t xs).2 := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨o,v⟩ := z
    by_cases ht : v<t
    · have hHead : (Action.invoke c o::(A o v).1) <+ (timedBatch A c t ((o,v)::zs)).1 := by
        cases hA : (A o v).2
        · simp only [timedBatch,ht,if_true,hA,Bool.false_eq_true,if_false]
          exact (List.prefix_append _ _).sublist.cons₂ _
        · simp [timedBatch,ht,hA]
      have hB := h (o,v) List.mem_cons_self ht hHead
      cases ha : (A o v).2
      · have hB' : (B o v).2=false := hB.trans ha
        simp only [timedBatch,ht,if_true,ha,hB',Bool.false_eq_true,if_false]
        apply ih
        intro z hz ht₀ hzI
        apply h z (List.mem_cons_of_mem _ hz) ht₀
        simp only [timedBatch,ht,if_true,ha,Bool.false_eq_true,if_false]
        exact (hzI.trans (List.sublist_append_right _ _)).cons _
      · simp [timedBatch,ht,ha,hB]
    · simp only [timedBatch,ht,if_false]
      apply ih
      intro z hz ht₀ hzI
      exact h z (List.mem_cons_of_mem _ hz) ht₀ (by simpa only [timedBatch,ht,if_false] using hzI)

theorem timedBatch_replacement_split_captured
    (A B : O→V→List (Action C O)×Bool) (c : C) (t : V) (xs : List (O×V))
    (isCore : O→Bool)
    (h : ∀ z∈xs,z.2<t → (Action.invoke c z.1::(A z.1 z.2).1) <+ (timedBatch A c t xs).1 →
      (B z.1 z.2).2=(A z.1 z.2).2) :
    (timedBatch A c t xs).2=true ↔
      (timedBatch B c t (xs.filter (fun z=>isCore z.1))).2=true ∧
      (timedBatch B c t (xs.filter (fun z=> !(isCore z.1)))).2=true := by
  rw [←timedBatch_replacement_at_captured A B c t xs h]
  simp only [timedBatch_bit_iff_all_eligible_rejected,List.mem_filter,Bool.not_eq_true]
  constructor
  · intro h
    exact ⟨fun _ hz=>h _ hz.1,fun _ hz=>h _ hz.1⟩
  · rintro ⟨hP,hN⟩ z hz ht
    cases he : isCore z.1
    · exact hN z ⟨hz,by simp [he]⟩ ht
    · exact hP z ⟨hz,he⟩ ht


end
end JSP960.TrueFourCycle

