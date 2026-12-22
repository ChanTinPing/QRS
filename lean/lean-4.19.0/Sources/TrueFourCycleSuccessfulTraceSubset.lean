module

public import TrueFourCycleForwardInvokeTransport
public import BookJointSurvivalCommonFuel
@[expose] public section

/-! Positive calls in a successful prerecorded scan contain every
eligible child subtree. At a fixed threshold, changing the root
menu to a subset therefore preserves the Boolean and only removes
invocation stamps, when matched children and root annotations agree.
This assertion is not true for failed parent scans without first
taking their exact preceding-success prefix. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.InvocationProgram
noncomputable section
variable {O C V Z : Type*} [LinearOrder V]

theorem successful_timedBatch_child_included
    (run : O→V→List (Action C O)×Bool) (c : C) (t : V) (l : List (O×V))
    (hPass : (timedBatch run c t l).2=true)
    (q : O×V) (hq : q∈l) (ht : q.2<t) :
    (run q.1 q.2).2=false ∧
    Action.invoke c q.1∈(timedBatch run c t l).1 ∧
    (run q.1 q.2).1⊆(timedBatch run c t l).1 := by
  induction l with
  | nil => cases hq
  | cons a l ih =>
    obtain ⟨o,v⟩ := a
    by_cases hv : v<t
    · have hR : (run o v).2=false := by
        cases hB : (run o v).2
        · rfl
        · simp [timedBatch,hv,hB] at hPass
      have hOK : (timedBatch run c t l).2=true := by
        simpa only [timedBatch,hv,ite_eq_left,hR,Bool.false_eq_true,ite_false] using hPass
      rcases List.mem_cons.mp hq with rfl|hq
      · refine ⟨hR,?_,?_⟩
        · simp [timedBatch,hv,hR]
        · intro z hz
          simp only [timedBatch,hv,ite_eq_left,hR,Bool.false_eq_true,ite_false,List.mem_cons,List.mem_append]
          exact Or.inr (Or.inl hz)
      · obtain ⟨hF,hI,hS⟩ := ih hOK hq
        refine ⟨hF,?_,?_⟩
        · simp only [timedBatch,hv,ite_eq_left,hR,Bool.false_eq_true,ite_false,List.mem_cons,List.mem_append]
          exact Or.inr (Or.inr hI)
        · intro z hz
          simp only [timedBatch,hv,ite_eq_left,hR,Bool.false_eq_true,ite_false,List.mem_cons,List.mem_append]
          exact Or.inr (Or.inr (hS hz))
    · rcases List.mem_cons.mp hq with rfl|hq
      · exact (hv ht).elim
      · have hOK : (timedBatch run c t l).2=true := by simpa [timedBatch,hv] using hPass
        simpa [timedBatch,hv] using ih hOK hq

theorem invocationCode_mem_mono
    (stamp : C→O→Z) {A B : List (Action C O)} (h : A⊆B) :
    invocationCode stamp A⊆invocationCode stamp B := by
  intro z hz
  obtain ⟨⟨c,o⟩,hC,rfl⟩ := List.mem_map.mp hz
  exact List.mem_map.mpr ⟨(c,o),mem_invocations_iff.mpr (h (mem_invocations_iff.mp hC)),rfl⟩

set_option maxHeartbeats 950000 in
theorem timedBatch_restrict_successful_stamps
    {O₁ O₂ C₁ C₂ : Type*}
    (A : O₁→V→List (Action C₁ O₁)×Bool) (B : O₂→V→List (Action C₂ O₂)×Bool)
    (stamp₁ : C₁→O₁→Z) (stamp₂ : C₂→O₂→Z)
    (c : C₁) (d : C₂) (t : V) (xs : List (O₁×V)) (ys : List (O₂×V))
    (hPass : (timedBatch B d t ys).2=true)
    (hCover : ∀ a∈xs,a.2<t → ∃ b∈ys,b.2=a.2 ∧ stamp₁ c a.1=stamp₂ d b.1 ∧
      (A a.1 a.2).2=(B b.1 b.2).2 ∧
      invocationCode stamp₁ (A a.1 a.2).1⊆invocationCode stamp₂ (B b.1 b.2).1) :
    (timedBatch A c t xs).2=true ∧
    invocationCode stamp₁ (timedBatch A c t xs).1⊆invocationCode stamp₂ (timedBatch B d t ys).1 := by
  induction xs with
  | nil => exact ⟨rfl,by simp [invocationCode,timedBatch,invocations]⟩
  | cons p ps ih =>
    obtain ⟨o,v⟩ := p
    obtain ⟨hR,hS⟩ := ih (fun a ha ht => hCover a (List.mem_cons_of_mem _ ha) ht)
    by_cases ht : v<t
    · obtain ⟨b,hb,hbv,hTag,hEq,hChild⟩ := hCover (o,v) List.mem_cons_self ht
      have hBT : b.2<t := hbv.trans_lt ht
      obtain ⟨hF,hP,hSub⟩ := successful_timedBatch_child_included B d t ys hPass b hb hBT
      have hA : (A o v).2=false := hEq.trans hF
      have hChild' := hChild.trans (invocationCode_mem_mono stamp₂ hSub)
      have hTag' : stamp₁ c o∈invocationCode stamp₂ (timedBatch B d t ys).1 := by
        rw [hTag]
        have hh : stamp₂ d b.1∈invocationCode stamp₂ [Action.invoke d b.1] := by
          simp [invocationCode]
        exact invocationCode_mem_mono stamp₂ (fun _ he => (List.mem_singleton.mp he).symm ▸ hP) hh
      refine ⟨?_,?_⟩
      · simp [timedBatch,ht,hA,hR]
      · intro z hz
        simp only [timedBatch,ht,ite_eq_left,hA,Bool.false_eq_true,ite_false,
          invocationCode,invocations_invoke,invocations_append,List.map_cons,List.map_append,
          List.mem_cons,List.mem_append] at hz
        rcases hz with rfl|h|h
        · exact hTag'
        · exact hChild' h
        · exact hS h
    · simpa [timedBatch,ht] using And.intro hR hS

end
end JSP960.TrueFourCycle
