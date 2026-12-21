module

public import BookJointSurvivalTimeline
@[expose] public section

/-! Reading a type uses old focus endpoints but enrolls nothing. If
different focus edges see the same physical type, its third label has
already been enrolled when the second read occurs. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual InvocationProgram PhysicalInvocation
variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

noncomputable def stepSeen (seen : Finset ℕ) : Action C O → Finset ℕ
  | .read _ _ => seen
  | .invoke c o => insert (visit P c o).third seen

noncomputable def advance (seen : Finset ℕ) (xs : List (Action C O)) : Finset ℕ :=
  xs.foldl (stepSeen P) seen

@[simp] theorem advance_nil (seen : Finset ℕ) : advance P seen [] = seen := rfl
@[simp] theorem advance_cons (seen : Finset ℕ) (a : Action C O) (xs : List (Action C O)) :
    advance P seen (a::xs) = advance P (stepSeen P seen a) xs := rfl
@[simp] theorem advance_append (seen : Finset ℕ) (xs ys : List (Action C O)) :
    advance P seen (xs++ys) = advance P (advance P seen xs) ys := by simp [advance]
@[simp] theorem stepSeen_read (seen : Finset ℕ) (c : C) (o : O) :
    stepSeen P seen (.read c o) = seen := rfl
@[simp] theorem stepSeen_invoke (seen : Finset ℕ) (c : C) (o : O) :
    stepSeen P seen (.invoke c o) = insert (visit P c o).third seen := rfl
theorem advance_extends (seen : Finset ℕ) (xs : List (Action C O)) :
    seen ⊆ advance P seen xs := by
  induction xs generalizing seen with
  | nil => exact Finset.Subset.rfl
  | cons a xs ih =>
    rw [advance_cons]
    apply Finset.Subset.trans _ (ih _)
    cases a
    · exact Finset.Subset.rfl
    · exact Finset.subset_insert _ _

theorem advance_eq_seenAfter (seen : Finset ℕ) (xs : List (Action C O)) :
    advance P seen xs = seenAfter seen ((invocations xs).map fun p => visit P p.1 p.2) := by
  induction xs generalizing seen with
  | nil => simp [invocations]
  | cons a xs ih => cases a <;> simp [ih]

inductive Chronology : Finset ℕ → List (Action C O) → Prop where
  | nil (seen) : Chronology seen []
  | next {seen a as} {c : C} {o : O}
      (comesFrom : a = Action.read c o ∨ a = Action.invoke c o)
      (hCat : o ∈ P.catalog c) (hSeen : coversFocus seen (P.data c).focus)
      (hTail : Chronology (stepSeen P seen a) as) : Chronology seen (a :: as)

theorem Chronology.append {seen : Finset ℕ} {xs ys : List (Action C O)}
    (hx : Chronology P seen xs) (hy : Chronology P (advance P seen xs) ys) :
    Chronology P seen (xs++ys) := by
  induction hx with
  | nil => simpa using hy
  | next hh hm hc _ ih => exact .next hh hm hc (ih (by simpa using hy))

theorem Chronology.prefix {seen : Finset ℕ} {xs ys : List (Action C O)}
    (h : Chronology P seen (xs++ys)) : Chronology P seen xs := by
  induction xs generalizing seen with
  | nil => exact .nil _
  | cons a xs ih =>
    cases h with
    | next hh ho hm ht => exact .next hh ho hm (ih ht)

theorem Chronology.at_read {seen : Finset ℕ} {early late : List (Action C O)}
    {c : C} {o : O} (h : Chronology P seen (early++Action.read c o::late)) :
    o ∈ P.catalog c ∧ coversFocus (advance P seen early) (P.data c).focus := by
  induction early generalizing seen with
  | nil =>
    cases h with
    | next hh hC hF _ =>
      rcases hh with hh | hh
      · cases hh
        exact ⟨hC,hF⟩
      · cases hh
  | cons a early ih =>
    cases h with
    | next _ _ _ ht => exact ih ht

theorem Chronology.invoked_legal (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seen : Finset ℕ} {xs : List (Action C O)} (h : Chronology P seen xs) :
    VisitTrace g.toFinset seen ((invocations xs).map fun p => visit P p.1 p.2) := by
  induction h with
  | nil => exact .nil _
  | @next seen a as c o hab hCat hSeen _ ih =>
    rcases hab with rfl | rfl
    · exact ih
    · apply VisitTrace.cons
      · rw [(visit_spec P hCat).1]
        exact hHost _ (P.sound c o hCat).1
      · have h := hSeen _ (visit_spec P hCat).2
        intro b
        cases b
        · exact h.1
        · exact h.2
      · exact ih

private theorem readsMap_owned (c : C) (ls : List O) (hs : ls ⊆ P.catalog c)
    (seen : Finset ℕ) (hSeen : coversFocus seen (P.data c).focus) :
    Chronology P seen (ls.map (Action.read c)) := by
  induction ls with
  | nil => exact .nil _
  | cons o ls ih =>
    have hcat : o ∈ P.catalog c := hs (List.mem_cons_self ..)
    exact .next (Or.inl rfl) hcat hSeen (ih (fun {_} h => hs (List.mem_cons_of_mem _ h)))

private theorem timeline_child_covered {c : C} {o : O} {seen : Finset ℕ}
    (ho : o ∈ P.catalog c) (hSeen : coversFocus seen (P.data c).focus) :
    coversFocus (stepSeen P seen (.invoke c o)) (P.data (P.next o)).focus := by
  apply PivotVisit.covers_child
  · have h := hSeen _ (visit_spec P ho).2
    intro b
    cases b
    · exact h.1
    · exact h.2
  · rw [P.childFocus c o ho,(visit_spec P ho).1]
    exact Finset.sdiff_subset

theorem timedBatch_safe
    (c : C) (t : V) (ls : List (O × V)) (hc : ∀ p ∈ ls, p.1 ∈ P.catalog c)
    (runChild : O → V → List (Action C O) × Bool)
    (hr : ∀ o ∈ P.catalog c, ∀ v seen, coversFocus seen (P.data (P.next o)).focus →
      Chronology P seen (runChild o v).1)
    (seen : Finset ℕ) (hSeen : coversFocus seen (P.data c).focus) :
    Chronology P seen (timedBatch runChild c t ls).1 := by
  induction ls generalizing seen with
  | nil => exact .nil _
  | cons p ls ih =>
    rcases p with ⟨o,v⟩
    have ho := hc (o,v) (by simp)
    have hTail := fun p hp => hc p (List.mem_cons_of_mem _ hp)
    by_cases ht : v < t
    · have hC := hr o ho v _ (timeline_child_covered P ho hSeen)
      cases hB : (runChild o v).2
      · simp only [timedBatch,ht,ite_true,hB,ite_false,Bool.false_eq_true]
        apply Chronology.next (Or.inr rfl) ho hSeen
        apply hC.append
        apply ih hTail
        exact hSeen.mono ((Finset.subset_insert _ _).trans (advance_extends P _ _))
      · simp only [timedBatch,ht,ite_true,hB]
        exact .next (Or.inr rfl) ho hSeen hC
    · simp only [timedBatch,ht,ite_false]
      exact ih hTail seen hSeen

theorem timed_safe (get : O → V) (j : ℕ) (c : C) (t : V) (seen : Finset ℕ)
    (hSeen : coversFocus seen (P.data c).focus) :
    Chronology P seen (timed get P.catalog P.next j c t).1 := by
  induction j generalizing c t seen with
  | zero => exact .nil _
  | succ k ih =>
    rw [timed]
    apply (readsMap_owned P c (P.catalog c) (fun _ h => h) seen hSeen).append
    apply timedBatch_safe P c t _ (fun _ hp => fst_mem_of_ordered hp)
    · intro o _ v s hs
      exact ih (P.next o) v s hs
    · exact hSeen.mono (advance_extends P _ _)

theorem timedBook_safe (get : O → V) (j : ℕ) (t : V)
    (cs : List C) (seen : Finset ℕ) (hRoots : ∀ c ∈ cs, coversFocus seen (P.data c).focus) :
    Chronology P seen (timedBook get P.catalog P.next j t cs).1 := by
  induction cs generalizing seen with
  | nil => exact .nil _
  | cons c cs ih =>
    have hFirst := timed_safe P get j c t seen (hRoots c (by simp))
    cases hRes : (timed get P.catalog P.next j c t).2
    · simpa only [timedBook,hRes,Bool.false_eq_true,ite_false] using hFirst
    · simp only [timedBook,hRes,ite_true]
      apply hFirst.append
      apply ih
      intro q hq
      exact (hRoots q (List.mem_cons_of_mem _ hq)).mono (advance_extends P _ _)

/-- A prospective repeated eager type at distinct foci has fully known
support even before processing the second read. There is no appeal to
either occurrence being below cutoff or eventually invoked. -/
theorem two_reads_already_enrolled {seen : Finset ℕ} {early middle late : List (Action C O)}
    {c d : C} {o p : O} {e f : Edge}
    (h : Chronology P seen (early++Action.read c o::(middle++Action.read d p::late)))
    (hKind : P.kind o = P.kind p)
    (he : e ∈ (P.data c).focus) (heF : e ∈ faceEdges (P.kind o))
    (hf : f ∈ (P.data d).focus) (hfF : f ∈ faceEdges (P.kind p))
    (hne : e ≠ f) :
    faceVerts (P.kind p) ⊆ advance P seen (early++Action.read c o::middle) := by
  have ho := (h.at_read).2 e he
  have hx : Chronology P seen ((early++Action.read c o::middle)++Action.read d p::late) := by
    simpa only [List.append_assoc,List.cons_append] using h
  have hp := (hx.at_read).2 f hf
  have hm : advance P seen early ⊆ advance P seen (early++Action.read c o::middle) := by
    rw [advance_append]
    exact advance_extends P _ _
  exact two_focus_resources_enroll_face (hKind ▸ heF) hfF hne (hm ho.1) (hm ho.2) hp.1 hp.2

end JSP960.BookJointSurvival.Timeline
