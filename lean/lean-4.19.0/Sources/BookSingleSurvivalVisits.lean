module

public import BookSingleSurvivalReplay
@[expose] public section

/-!
# Chronological visit instrumentation for eager occurrence scans

Read logs alone lose invocations whose candidate list is empty. This
instrumented evaluator logs each actual child entry, including empty
and capped calls, while leaving the words read and the Boolean outcome
unchanged. The next chronological-enrollment layer can therefore use
actual child births rather than treating every eager clock read as a
birth.
-/

namespace JSP960.BookSingleSurvival.Visits

open TerminalInvariants RemovalProcess Catalog Eager Replay
open scoped List

universe u v

section Generic
variable {O : Type u} {V : Type v} [LinearOrder V]

inductive Event (O : Type u)
  | read (loc : O)
  | enter (loc : O)

def Event.address : Event O → O
  | .read o => o
  | .enter o => o

def Event.readAddress : Event O → Option O
  | .read o => some o
  | .enter _ => none

def words (tr : List (Event O)) : List O := tr.filterMap Event.readAddress

@[simp] theorem words_nil : words ([] : List (Event O)) = [] := rfl
@[simp] theorem words_append (a b : List (Event O)) : words (a ++ b) = words a ++ words b := by
  simp [words]

@[simp] theorem words_read_cons (o : O) (tr : List (Event O)) :
    words (.read o :: tr) = o :: words tr := by simp [words, Event.readAddress]

@[simp] theorem words_enter_cons (o : O) (tr : List (Event O)) :
    words (.enter o :: tr) = words tr := by simp [words, List.filterMap_cons, Event.readAddress]

@[simp] theorem words_read_map (os : List O) : words (os.map Event.read) = os := by
  induction os <;> simp [*]

/-- Chronological visit of the known list. The entry is written before
executing the subcall, not before its priority is read. -/
def orderedVisits (call : O → V → List (Event O) × Bool) (t : V) :
    List (O × V) → List (Event O) × Bool
  | [] => ([], true)
  | (o,v) :: rest =>
    if v < t then
      let child := call o v
      let chosen := .enter o :: child.1
      if child.2 then (chosen, false)
      else (chosen ++ (orderedVisits call t rest).1, (orderedVisits call t rest).2)
    else orderedVisits call t rest

theorem orderedVisits_replays (p : O → V → Program O V Bool)
    (call : O → V → List (Event O) × Bool) (get : O → V)
    (hc : ∀ o v, (words (call o v).1, (call o v).2) = ((p o v).run get))
    (t : V) (ord : List (O × V)) :
    (words (orderedVisits call t ord).1, (orderedVisits call t ord).2) =
      (tryChronological p t ord).run get := by
  induction ord with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨o,v⟩
    by_cases hv : v < t
    · simp only [orderedVisits, tryChronological, ite_eq_left hv, run_bind, ← hc o v]
      cases (call o v).2
      · simp only [Bool.false_eq_true, ite_false, words_append, words_enter_cons]
        rw [← ih]
      · simp [Program.run]
    · simpa only [orderedVisits, tryChronological, hv, ite_false] using ih

/-- Every event in the chronological part is either an immediate child
entry, or is below a genuinely entered child. In the latter case the
entire child event list follows that entry, as an ordered sublist. -/
theorem orderedVisits_event_origin (call : O → V → List (Event O) × Bool)
    (t : V) (ord : List (O × V)) (e : Event O)
    (he : e ∈ (orderedVisits call t ord).1) :
    ∃ pair ∈ ord, pair.2 < t ∧
      (e = .enter pair.1 ∨
        (e ∈ (call pair.1 pair.2).1 ∧
          (.enter pair.1 :: (call pair.1 pair.2).1) <+ (orderedVisits call t ord).1)) := by
  induction ord with
  | nil => simp [orderedVisits] at he
  | cons pair rest ih =>
    rcases pair with ⟨o,v⟩
    by_cases hv : v < t
    · cases hb : (call o v).2
      · have hp : e ∈ (.enter o :: (call o v).1) ++ (orderedVisits call t rest).1 := by
          simpa only [orderedVisits, hv, ite_true, hb, Bool.false_eq_true, ite_false] using he
        rcases List.mem_append.mp hp with hh | hh
        · rcases List.mem_cons.mp hh with rfl | hh
          · exact ⟨(o,v), List.mem_cons_self, hv, Or.inl rfl⟩
          · exact ⟨(o,v), List.mem_cons_self, hv, Or.inr ⟨hh, by
              simpa only [orderedVisits, hv, ite_true, hb, Bool.false_eq_true, ite_false] using
                (List.sublist_append_left (.enter o :: (call o v).1) (orderedVisits call t rest).1)⟩⟩
        · obtain ⟨p, hp, ht, hh⟩ := ih hh
          refine ⟨p, List.mem_cons_of_mem _ hp, ht, ?_⟩
          rcases hh with h | ⟨h, hs⟩
          · exact Or.inl h
          · refine Or.inr ⟨h, hs.trans ?_⟩
            simpa only [orderedVisits, hv, ite_true, hb, Bool.false_eq_true, ite_false] using
              List.sublist_append_right (.enter o :: (call o v).1)
                (orderedVisits call t rest).1
      · have hp : e ∈ .enter o :: (call o v).1 := by
          simpa only [orderedVisits, hv, ite_true, hb] using he
        rcases List.mem_cons.mp hp with rfl | h
        · exact ⟨(o,v), List.mem_cons_self, hv, Or.inl rfl⟩
        · exact ⟨(o,v), List.mem_cons_self, hv, Or.inr ⟨h, by simp [orderedVisits, hv, hb]⟩⟩
    · obtain ⟨p, hp, ht, h⟩ := ih (by simpa [orderedVisits, hv] using he)
      exact ⟨p, List.mem_cons_of_mem _ hp, ht, by simpa [orderedVisits, hv] using h⟩

/-- Eagerly list all candidate reads before recording any child entries. -/
def scannerVisits (children : O → List O) (get : O → V) :
    Nat → V → List O → List (Event O) × Bool
  | 0, _, _ => ([], true)
  | k + 1, t, os =>
    let ord := (os.map (fun o => (o, get o))).mergeSort fun x y => decide (x.2 ≤ y.2)
    let afterReads := orderedVisits (fun o v => scannerVisits children get k v (children o)) t ord
    (os.map Event.read ++ afterReads.1, afterReads.2)

/-- Forgetting the extra visit records gives exactly the original eager
scanner, including the precise ordering and any early stop. -/
theorem scannerVisits_replays (children : O → List O) (get : O → V)
    (fuel : Nat) (t : V) (os : List O) :
    (words (scannerVisits children get fuel t os).1, (scannerVisits children get fuel t os).2) =
      (scanner children fuel t os).run get := by
  induction fuel generalizing t os with
  | zero => rfl
  | succ k ih =>
    simp only [scannerVisits, scanner, eagerStep, run_readAll, words_append, words_read_map]
    have hs := orderedVisits_replays (fun o v => scanner children k v (children o))
      (fun o v => scannerVisits children get k v (children o)) get
      (fun o v => ih v (children o)) t ((os.map (fun o => (o, get o))).mergeSort
        (fun x y => decide (x.2 ≤ y.2)))
    exact congrArg (fun r : List O × Bool => (os ++ r.1, r.2)) hs

end Generic

section Canonical

noncomputable section

variable {Root : Type u} {V : Type v} [LinearOrder V]
variable {g : Graph} {os : List Offer} {L : Nat}

/-- The entry events on the ancestry leading from a starting call to a
descendant, in their actual forward order. -/
def ancestryEntries (c : Call Root g os L) :
    List (OfferType os) → List (Event (Address Root g os L))
  | [] => []
  | T :: path => .enter (c, T) :: ancestryEntries (nextCall (c, T)) path

/-- Each selected descendant on an ancestry has clock strictly below its
parent threshold. -/
def decreases (get : Address Root g os L → V) (c : Call Root g os L) (t : V) :
    List (OfferType os) → Prop
  | [] => True
  | T :: path => get (c, T) < t ∧ decreases get (nextCall (c, T)) (get (c, T)) path

/-- The trace of a canonical call, retaining both kinds of events. -/
def canonicalVisits (c : Call Root g os L) (fuel : Nat) (t : V)
    (get : Address Root g os L → V) : List (Event (Address Root g os L)) × Bool :=
  scannerVisits (fun o => catalog (nextCall o)) get fuel t (catalog c)

theorem canonicalVisits_replays (c : Call Root g os L) (fuel : Nat) (t : V)
    (get : Address Root g os L → V) :
    (words (canonicalVisits c fuel t get).1, (canonicalVisits c fuel t get).2) =
      (callScan c fuel t).run get :=
  scannerVisits_replays _ _ _ _ _

/-- Every concrete event comes with its actual chronological ancestor
entries. They occur as an ordered sublist strictly before the event,
and their raw times strictly decrease along the chain. -/
theorem event_has_entered_ancestry (c : Call Root g os L) (fuel : Nat) (t : V)
    (get : Address Root g os L → V) (e : Event (Address Root g os L))
    (he : e ∈ (canonicalVisits c fuel t get).1) :
    ∃ path, path.length < fuel ∧ (e.address).1 = follow c path ∧
      decreases get c t path ∧
      (ancestryEntries c path ++ [e]) <+ (canonicalVisits c fuel t get).1 := by
  induction fuel generalizing c t with
  | zero => simp [canonicalVisits, scannerVisits] at he
  | succ j ih =>
    let ord := ((catalog c).map (fun o => (o, get o))).mergeSort
      (fun x y => decide (x.2 ≤ y.2))
    let call := fun o v => canonicalVisits (nextCall o) j v get
    have he' : e ∈ (catalog c).map Event.read ++ (orderedVisits call t ord).1 := he
    rcases List.mem_append.mp he' with hr | hc
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hr
      exact ⟨[], by simp, (catalog_mem.mp ho).1, True.intro,
        List.singleton_sublist.mpr he⟩
    · obtain ⟨p, hp, ht, h⟩ := orderedVisits_event_origin call t ord e hc
      have hperm := List.mergeSort_perm ((catalog c).map (fun o => (o, get o)))
        (fun x y => decide (x.2 ≤ y.2))
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hp)
      have hown := (catalog_mem.mp ho).1
      rcases h with rfl | ⟨hch, hsub⟩
      · exact ⟨[], by simp, hown, True.intro, List.singleton_sublist.mpr he⟩
      · obtain ⟨path, hlen, hpath, hdec, hs⟩ := ih (nextCall o) (get o) hch
        obtain ⟨owner, T⟩ := o
        change owner = c at hown
        subst owner
        refine ⟨T :: path, Nat.succ_lt_succ hlen, hpath, ⟨ht, hdec⟩, ?_⟩
        change (.enter (c,T) :: (ancestryEntries (nextCall (c,T)) path ++ [e])) <+
          (catalog c).map Event.read ++ (orderedVisits call t ord).1
        exact ((hs.cons_cons _).trans hsub).trans (List.sublist_append_right _ _)

/-- Logical addresses paid by an entered ancestry. The final eager-only
read is not itself counted as a visited child. -/
def ancestryAddresses (c : Call Root g os L) : List (OfferType os) → List (Address Root g os L)
  | [] => []
  | T :: path => (c, T) :: ancestryAddresses (nextCall (c, T)) path

theorem decreases_all_below (get : Address Root g os L → V)
    (c : Call Root g os L) (t : V) (path : List (OfferType os))
    (h : decreases get c t path) :
    ∀ q ∈ ancestryAddresses c path, get q < t := by
  induction path generalizing c t with
  | nil => simp [ancestryAddresses]
  | cons T path ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hm
    · exact h.1
    · exact (ih (nextCall (c, T)) (get (c, T)) h.2 q hm).trans h.1

/-- The ancestor list is a genuine fixed decreasing clock chain of the
kind used by the raw factorial cutoff. -/
theorem decreases_pairwise (get : Address Root g os L → V)
    (c : Call Root g os L) (t : V) (path : List (OfferType os))
    (h : decreases get c t path) :
    (ancestryAddresses c path).Pairwise (fun p q => get q < get p) := by
  induction path generalizing c t with
  | nil => simp [ancestryAddresses]
  | cons T path ih =>
    apply List.pairwise_cons.mpr
    exact ⟨decreases_all_below get _ _ _ h.2, ih _ _ h.2⟩

end
end Canonical

end JSP960.BookSingleSurvival.Visits
