module

public import BookJointSurvivalPhysicalInvocation
@[expose] public section

/-! One chronology preserving both early candidate-clock reads and actual
child invocations. Reads never change enrolled labels. -/

namespace JSP960.BookJointSurvival.Timeline

open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager InvocationProgram
variable {O C V : Type*} [LinearOrder V]

inductive Action (C O : Type*) where
  | read : C → O → Action C O
  | invoke : C → O → Action C O

def reads : List (Action C O) → List O :=
  List.filterMap fun a => match a with | .read _ o => some o | .invoke _ _ => none

def invocations : List (Action C O) → List (C × O) :=
  List.filterMap fun a => match a with | .read _ _ => none | .invoke c o => some (c,o)

@[simp] theorem reads_read (c : C) (o : O) (xs : List (Action C O)) :
    reads (.read c o :: xs) = o :: reads xs := rfl
@[simp] theorem reads_invoke (c : C) (o : O) (xs : List (Action C O)) :
    reads (.invoke c o :: xs) = reads xs := rfl
@[simp] theorem invocations_read (c : C) (o : O) (xs : List (Action C O)) :
    invocations (.read c o :: xs) = invocations xs := rfl
@[simp] theorem invocations_invoke (c : C) (o : O) (xs : List (Action C O)) :
    invocations (.invoke c o :: xs) = (c,o) :: invocations xs := rfl
@[simp] theorem reads_append (xs ys : List (Action C O)) :
    reads (xs++ys) = reads xs ++ reads ys := by simp [reads]
@[simp] theorem invocations_append (xs ys : List (Action C O)) :
    invocations (xs++ys) = invocations xs ++ invocations ys := by simp [invocations]
@[simp] theorem reads_readsMap (c : C) (os : List O) :
    reads (os.map (Action.read c)) = os := by induction os <;> simp_all [reads]
@[simp] theorem invocations_readsMap (c : C) (os : List O) :
    invocations (os.map (Action.read c)) = [] := by induction os <;> simp_all [invocations]

def timedBatch (runChild : O → V → List (Action C O) × Bool) (c : C) (t : V) :
    List (O × V) → List (Action C O) × Bool
  | [] => ([],true)
  | (o,v) :: rest =>
    if v < t then
      let child := runChild o v
      if child.2 then (.invoke c o :: child.1,false)
      else let later := timedBatch runChild c t rest
           (.invoke c o :: (child.1 ++ later.1),later.2)
    else timedBatch runChild c t rest

theorem timedBatch_invocations (runChild : O → V → List (Action C O) × Bool)
    (c : C) (t : V) (ls : List (O × V)) :
    (invocations (timedBatch runChild c t ls).1,(timedBatch runChild c t ls).2) =
      runBatch (fun o v => (invocations (runChild o v).1,(runChild o v).2)) c t ls := by
  induction ls with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨o,v⟩
    by_cases ht : v < t
    · cases hb : (runChild o v).2 <;> simp [timedBatch,runBatch,ht,hb,← ih]
    · simp [timedBatch,runBatch,ht,ih]

theorem timedBatch_reads (get : O → V) (runChild : O → V → List (Action C O) × Bool)
    (call : O → V → Program O V Bool) (c : C) (t : V) (ls : List (O × V))
    (h : ∀ p ∈ ls, (reads (runChild p.1 p.2).1,(runChild p.1 p.2).2) =
      (call p.1 p.2).run get) :
    (reads (timedBatch runChild c t ls).1,(timedBatch runChild c t ls).2) =
      (tryChronological call t ls).run get := by
  induction ls with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨o,v⟩
    have hc := h (o,v) (by simp)
    have hr := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    change reads (runChild o v).1 = ((call o v).run get).1 at h1
    change (runChild o v).2 = ((call o v).run get).2 at h2
    by_cases ht : v < t
    · cases hb : ((call o v).run get).2 <;>
        simp [timedBatch,tryChronological,ht,run_bind,h1,h2,hb,Program.run,← hr]
    · simpa only [timedBatch,tryChronological,ht,ite_false] using hr

def timed (get : O → V) (catalog : C → List O) (next : O → C) :
    ℕ → C → V → List (Action C O) × Bool
  | 0, _, _ => ([],true)
  | j+1, c, t =>
    let more := timedBatch (fun o v => timed get catalog next j (next o) v)
      c t (ordered get (catalog c))
    ((catalog c).map (Action.read c) ++ more.1, more.2)

theorem timed_invocations (get : O → V) (catalog : C → List O) (next : O → C)
    (j : ℕ) (c : C) (t : V) :
    (invocations (timed get catalog next j c t).1,(timed get catalog next j c t).2) =
      run get catalog next j c t := by
  induction j generalizing c t with
  | zero => rfl
  | succ j ih =>
    simp only [timed,run,invocations_append,invocations_readsMap,List.nil_append,
      timedBatch_invocations,ih]

theorem timed_reads (get : O → V) (catalog : C → List O) (next : O → C)
    (j : ℕ) (c : C) (t : V) :
    (reads (timed get catalog next j c t).1,(timed get catalog next j c t).2) =
      ((scanner (catalog ∘ next) j t (catalog c)).run get) := by
  induction j generalizing c t with
  | zero => rfl
  | succ j ih =>
    simp only [timed,scanner,eagerStep,run_readAll,reads_append,reads_readsMap]
    have hh := timedBatch_reads get (fun o v => timed get catalog next j (next o) v)
      (fun o v => scanner (catalog ∘ next) j v (catalog (next o))) c t
      (ordered get (catalog c)) (fun p _ => ih (next p.1) p.2)
    exact congrArg (fun p : List O × Bool => (catalog c ++ p.1,p.2)) hh

def timedBook (get : O → V) (catalog : C → List O) (next : O → C)
    (fuel : ℕ) (t : V) : List C → List (Action C O) × Bool
  | [] => ([],true)
  | c :: rest =>
    let first := timed get catalog next fuel c t
    if first.2 then
      let later := timedBook get catalog next fuel t rest
      (first.1 ++ later.1,later.2)
    else (first.1,false)

theorem timedBook_invocations (get : O → V) (catalog : C → List O) (next : O → C)
    (fuel : ℕ) (t : V) (cs : List C) :
    (invocations (timedBook get catalog next fuel t cs).1,(timedBook get catalog next fuel t cs).2) =
      runBook get catalog next fuel t cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hh := timed_invocations get catalog next fuel c t
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    change invocations (timed get catalog next fuel c t).1 = (run get catalog next fuel c t).1 at h1
    change (timed get catalog next fuel c t).2 = (run get catalog next fuel c t).2 at h2
    cases hc : (run get catalog next fuel c t).2 <;>
      simp [timedBook,runBook,h1,h2,hc,← ih]

theorem timedBook_reads (get : O → V) (catalog : C → List O) (next : O → C)
    (fuel : ℕ) (t : V) (cs : List C) :
    (reads (timedBook get catalog next fuel t cs).1,(timedBook get catalog next fuel t cs).2) =
      (book (catalog ∘ next) fuel (cs.map fun c => (t,catalog c))).run get := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hh := timed_reads get catalog next fuel c t
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    change reads (timed get catalog next fuel c t).1 =
      ((scanner (catalog ∘ next) fuel t (catalog c)).run get).1 at h1
    change (timed get catalog next fuel c t).2 =
      ((scanner (catalog ∘ next) fuel t (catalog c)).run get).2 at h2
    cases hc : ((scanner (catalog ∘ next) fuel t (catalog c)).run get).2 <;>
      simp [timedBook,book,run_bind,h1,h2,hc,Program.run,← ih]

end JSP960.BookJointSurvival.Timeline
