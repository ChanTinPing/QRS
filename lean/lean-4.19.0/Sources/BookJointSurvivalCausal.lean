module

public import BookJointSurvivalBirthOwnership
@[expose] public section

/-! Every invocation is preceded by its actual raw read, and every
nonroot reader was entered by an actual invocation earlier in the same
timeline. The available states remember events rather than unexecuted
candidate-list geometry. -/

namespace JSP960.BookJointSurvival.Timeline
open InvocationProgram
variable {O C V : Type*} [LinearOrder V]

abbrev Ready (C O : Type*) := Set C × Set (C×O)

def qualifies (s : Ready C O) : Action C O → Prop
  | .read c _ => c ∈ s.1
  | .invoke c o => (c,o) ∈ s.2

def remember (next : O → C) (s : Ready C O) : Action C O → Ready C O
  | .read c o => (s.1,insert (c,o) s.2)
  | .invoke _ o => (insert (next o) s.1,s.2)

def memory (next : O → C) (s : Ready C O) (xs : List (Action C O)) : Ready C O :=
  xs.foldl (remember next) s

@[simp] theorem memory_nil (next : O → C) (s : Ready C O) : memory next s [] = s := rfl
@[simp] theorem memory_cons (next : O → C) (s : Ready C O) (a : Action C O) (xs : List (Action C O)) :
    memory next s (a::xs) = memory next (remember next s a) xs := rfl

@[simp] theorem memory_append (next : O → C) (s : Ready C O) (xs ys : List (Action C O)) :
    memory next s (xs++ys) = memory next (memory next s xs) ys := by simp [memory]

theorem memory_extends (next : O → C) (s : Ready C O) (xs : List (Action C O)) :
    s.1 ⊆ (memory next s xs).1 ∧ s.2 ⊆ (memory next s xs).2 := by
  induction xs generalizing s with
  | nil => exact ⟨Set.Subset.rfl,Set.Subset.rfl⟩
  | cons a xs ih =>
    rw [memory_cons]
    have hh := ih (remember next s a)
    cases a
    · exact ⟨hh.1,(Set.subset_insert _ _).trans hh.2⟩
    · exact ⟨(Set.subset_insert _ _).trans hh.1,hh.2⟩

theorem memory_read_iff (next : O → C) (s : Ready C O) (xs : List (Action C O))
    (c : C) (o : O) :
    (c,o) ∈ (memory next s xs).2 ↔ (c,o) ∈ s.2 ∨ Action.read c o ∈ xs := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    cases a with
    | read d p =>
      rw [memory_cons,ih]
      simp [remember,Action.read.injEq,or_assoc,or_left_comm]
    | invoke d p => simp [ih,remember]

theorem memory_caller_iff (next : O → C) (s : Ready C O) (xs : List (Action C O))
    (c : C) :
    c ∈ (memory next s xs).1 ↔ c ∈ s.1 ∨ ∃ d o, Action.invoke d o ∈ xs ∧ next o = c := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    cases a with
    | read d p => simp [ih,remember]
    | invoke d p =>
      rw [memory_cons,ih]
      simp only [remember,Set.mem_insert_iff,List.mem_cons,Action.invoke.injEq]
      constructor
      · rintro ((rfl | hc) | h)
        · exact Or.inr ⟨d,p,Or.inl ⟨rfl,rfl⟩,rfl⟩
        · exact Or.inl hc
        · obtain ⟨d,o,hm,he⟩ := h
          exact Or.inr ⟨d,o,Or.inr hm,he⟩
      · rintro (hc | ⟨x,o,(⟨rfl,rfl⟩|hm),he⟩)
        · exact Or.inl (Or.inr hc)
        · exact Or.inl (Or.inl he.symm)
        · exact Or.inr ⟨x,o,hm,he⟩

inductive Causal (next : O → C) : Ready C O → List (Action C O) → Prop where
  | nil (s) : Causal next s []
  | cons {s e es} : qualifies s e → Causal next (remember next s e) es → Causal next s (e::es)

theorem Causal.append {next : O → C} {s : Ready C O} {xs ys : List (Action C O)}
    (hx : Causal next s xs) (hy : Causal next (memory next s xs) ys) :
    Causal next s (xs++ys) := by
  induction hx with
  | nil => simpa using hy
  | cons hq _ ih => exact .cons hq (ih hy)

theorem Causal.at {next : O → C} {s : Ready C O} {xs ys : List (Action C O)} {e : Action C O}
    (h : Causal next s (xs++e::ys)) : qualifies (memory next s xs) e := by
  induction xs generalizing s with
  | nil => cases h; assumption
  | cons a xs ih => cases h; exact ih (by assumption)

theorem Causal.invoke_has_read {next : O → C} {roots : Set C}
    {xs ys : List (Action C O)} {c : C} {o : O}
    (h : Causal next (roots,∅) (xs++Action.invoke c o::ys)) :
    Action.read c o ∈ xs := by
  have hh := h.at
  unfold qualifies at hh
  simpa [memory_read_iff] using hh

theorem Causal.read_caller_source {next : O → C} {roots : Set C}
    {xs ys : List (Action C O)} {c : C} {o : O}
    (h : Causal next (roots,∅) (xs++Action.read c o::ys)) :
    c ∈ roots ∨ ∃ d z, Action.invoke d z ∈ xs ∧ next z = c := by
  have hh := h.at
  unfold qualifies at hh
  exact (memory_caller_iff next (roots,∅) xs c).mp hh

private theorem causal_read_list (next : O → C) (c : C) (os : List O) (s : Ready C O)
    (h : c ∈ s.1) : Causal next s (os.map (Action.read c)) := by
  induction os generalizing s with
  | nil => exact .nil _
  | cons o os ih => exact .cons h (ih _ h)

theorem timedBatch_causal (next : O → C) (c : C) (t : V) (xs : List (O × V))
    (rc : O → V → List (Action C O) × Bool)
    (hr : ∀ p ∈ xs, ∀ s : Ready C O, next p.1 ∈ s.1 → Causal next s (rc p.1 p.2).1)
    (s : Ready C O) (hRead : ∀ p ∈ xs, (c,p.1) ∈ s.2) :
    Causal next s (timedBatch rc c t xs).1 := by
  induction xs generalizing s with
  | nil => exact .nil _
  | cons p xs ih =>
    rcases p with ⟨o,v⟩
    have hh := fun p hp => hr p (List.mem_cons_of_mem _ hp)
    have hc : (c,o) ∈ s.2 := hRead (o,v) List.mem_cons_self
    by_cases ht : v < t
    · have hmem : next o ∈ (remember next s (.invoke c o)).1 := Set.mem_insert _ _
      have ha := hr (o,v) List.mem_cons_self _ hmem
      cases hb : (rc o v).2
      · simp only [timedBatch,ht,ite_true,hb,Bool.false_eq_true,ite_false]
        apply Causal.cons (e := Action.invoke c o) hc
        apply ha.append
        apply ih hh
        intro p hp
        exact (memory_extends next (remember next s (.invoke c o)) _).2
          (hRead p (List.mem_cons_of_mem _ hp))
      · simp only [timedBatch,ht,ite_true,hb]
        exact .cons (e := Action.invoke c o) hc ha
    · simp only [timedBatch,ht,ite_false]
      exact ih hh s (fun p hp => hRead p (List.mem_cons_of_mem _ hp))

theorem timed_causal (get : O → V) (catalog : C → List O) (next : O → C) (fuel : ℕ)
    (c : C) (t : V) (s : Ready C O) (hc : c ∈ s.1) :
    Causal next s (timed get catalog next fuel c t).1 := by
  induction fuel generalizing c t s with
  | zero => exact .nil _
  | succ j ih =>
    rw [timed]
    apply (causal_read_list next c (catalog c) s hc).append
    apply timedBatch_causal
    · intro p _ s' hs
      exact ih (next p.1) p.2 s' hs
    · intro p hp
      apply (memory_read_iff ..).mpr
      exact Or.inr (List.mem_map.mpr ⟨p.1,fst_mem_of_ordered hp,rfl⟩)

theorem timedBook_causal (get : O → V) (catalog : C → List O) (next : O → C) (fuel : ℕ)
    (t : V) (cs : List C) (s : Ready C O) (hc : ∀ c ∈ cs, c ∈ s.1) :
    Causal next s (timedBook get catalog next fuel t cs).1 := by
  induction cs generalizing s with
  | nil => exact .nil _
  | cons c cs ih =>
    have hC := timed_causal get catalog next fuel c t s (hc c List.mem_cons_self)
    cases hr : (timed get catalog next fuel c t).2
    · simpa only [timedBook,hr,Bool.false_eq_true,ite_false] using hC
    · simp only [timedBook,hr,ite_true]
      apply hC.append
      apply ih
      intro d hd
      exact (memory_extends next s _).1 (hc d (List.mem_cons_of_mem _ hd))

end JSP960.BookJointSurvival.Timeline
