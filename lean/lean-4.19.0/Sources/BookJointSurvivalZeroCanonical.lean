module

public import BookJointSurvivalZeroBranch
public import BookSingleSurvivalVisitUnique
@[expose] public section

/-! Actual finite occurrence addresses supply all deterministic
hypotheses for the zero-extra no-conflict branch. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.VisitUnique InvocationProgram

variable {O C V : Type*} [LinearOrder V]

def forgetCaller : Action C O → Event O
  | .read _ o => .read o
  | .invoke _ o => .enter o

theorem timedBatch_forget (c : C) (t : V) (xs : List (O × V))
    (rc : O → V → List (Action C O) × Bool) :
    ((timedBatch rc c t xs).1.map forgetCaller,(timedBatch rc c t xs).2) =
      orderedVisits (fun o v => ((rc o v).1.map forgetCaller,(rc o v).2)) t xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨o,v⟩
    by_cases hv : v < t
    · cases hb : (rc o v).2 <;>
        simp [timedBatch,orderedVisits,hv,hb,forgetCaller,← ih]
    · simp [timedBatch,orderedVisits,hv,ih]

theorem timed_forget (get : O → V) (catalog : C → List O) (next : O → C) (fuel : ℕ) (c : C) (t : V) :
    ((timed get catalog next fuel c t).1.map forgetCaller,(timed get catalog next fuel c t).2) =
      scannerVisits (catalog ∘ next) get fuel t (catalog c) := by
  induction fuel generalizing c t with
  | zero => rfl
  | succ j ih =>
    have hh := timedBatch_forget c t (ordered get (catalog c))
      (fun o v => timed get catalog next j (next o) v)
    have hh' : (fun o v => ((timed get catalog next j (next o) v).1.map forgetCaller,
        (timed get catalog next j (next o) v).2)) =
        (fun o v => scannerVisits (catalog ∘ next) get j v (catalog (next o))) := by
      funext o v
      exact ih (next o) v
    rw [hh'] at hh
    have hm : ((catalog c).map (Action.read c)).map forgetCaller =
        (catalog c).map Event.read := by simp [List.map_map,Function.comp_def,forgetCaller]
    simp only [timed,scannerVisits,List.map_append,hm]
    exact congrArg (fun p : List (Event O) × Bool => ((catalog c).map Event.read ++ p.1,p.2)) hh

theorem timedBook_action_source (get : O → V) (catalog : C → List O) (next : O → C)
    (fuel : ℕ) (t : V) (cs : List C) {a : Action C O}
    (h : a ∈ (timedBook get catalog next fuel t cs).1) :
    ∃ c ∈ cs, a ∈ (timed get catalog next fuel c t).1 := by
  induction cs with
  | nil => simp [timedBook] at h
  | cons c cs ih =>
    cases hr : (timed get catalog next fuel c t).2
    · exact ⟨c,List.mem_cons_self,by simpa [timedBook,hr] using h⟩
    · simp only [timedBook,hr,ite_true,List.mem_append] at h
      rcases h with h | h
      · exact ⟨c,List.mem_cons_self,h⟩
      · obtain ⟨d,hd,h⟩ := ih h
        exact ⟨d,List.mem_cons_of_mem _ hd,h⟩

theorem mem_reads_iff {xs : List (Action C O)} {o : O} :
    o ∈ reads xs ↔ ∃ c, Action.read c o ∈ xs := by
  induction xs with
  | nil => simp [reads]
  | cons a xs ih =>
    cases a with
    | read c p =>
      rw [reads_read,List.mem_cons,ih]
      constructor
      · rintro (rfl | ⟨d,h⟩)
        · exact ⟨c,List.mem_cons_self⟩
        · exact ⟨d,List.mem_cons_of_mem _ h⟩
      · rintro ⟨d,h⟩
        rcases List.mem_cons.mp h with h | h
        · exact Or.inl (Action.read.inj h).2
        · exact Or.inr ⟨d,h⟩
    | invoke c p => simp [ih]

section Canonical
variable {Root : Type*} {g : Graph} {os : List Offer} {L : ℕ}
abbrev CallX := Call Root g os L
abbrev AddrX := Address Root g os L

theorem timed_canonical_action_root
    (get : AddrX (Root:=Root) (g:=g) (os:=os) (L:=L) → V)
    (fuel : ℕ) (t : V) (c : CallX (Root:=Root) (g:=g) (os:=os) (L:=L))
    {a : Action (CallX (Root:=Root) (g:=g) (os:=os) (L:=L)) (AddrX (Root:=Root) (g:=g) (os:=os) (L:=L))}
    (h : a ∈ (timed get catalog nextCall fuel c t).1) :
    (forgetCaller a).address.1.root = c.root := by
  have he := congrArg Prod.fst (timed_forget get catalog nextCall fuel c t)
  change (timed get catalog nextCall fuel c t).1.map forgetCaller = (canonicalVisits c fuel t get).1 at he
  apply event_root c fuel t get
  rw [← he]
  exact List.mem_map_of_mem h

theorem timed_canonical_book_nodup
    (get : AddrX (Root:=Root) (g:=g) (os:=os) (L:=L) → V)
    (fuel : ℕ) (t : V) (cs : List (CallX (Root:=Root) (g:=g) (os:=os) (L:=L)))
    (hDistinct : (cs.map Call.root).Nodup)
    (hDepth : ∀ c ∈ cs, fuel + c.history.back.length ≤ L+1) :
    (timedBook get catalog nextCall fuel t cs).1.Nodup := by
  induction cs with
  | nil => simp [timedBook]
  | cons c cs ih =>
    have he := congrArg Prod.fst (timed_forget get catalog nextCall fuel c t)
    change (timed get catalog nextCall fuel c t).1.map forgetCaller = (canonicalVisits c fuel t get).1 at he
    have hHere : (timed get catalog nextCall fuel c t).1.Nodup := by
      have h := canonicalVisits_nodup c fuel t get (hDepth c List.mem_cons_self)
      rw [← he] at h
      exact h.of_map _
    obtain ⟨hNot,hTail⟩ := List.nodup_cons.mp hDistinct
    cases hr : (timed get catalog nextCall fuel c t).2
    · simpa [timedBook,hr] using hHere
    · simp only [timedBook,hr,ite_true]
      apply hHere.append (ih hTail (fun d hd => hDepth d (List.mem_cons_of_mem _ hd)))
      apply List.disjoint_left.mpr
      intro a ha hb
      obtain ⟨d,hd,he⟩ := timedBook_action_source get catalog nextCall fuel t cs hb
      have hEq := (timed_canonical_action_root get fuel t c ha).symm.trans
        (timed_canonical_action_root get fuel t d he)
      exact hNot (hEq.symm ▸ List.mem_map_of_mem hd)

theorem actual_zero_extra_noConflict
    (hinit : ∀ T ∈ os, Eligible g T)
    (get : AddrX (Root:=Root) (g:=g) (os:=os) (L:=L) → V)
    (fuel : ℕ) (t : V) (cs : List (CallX (Root:=Root) (g:=g) (os:=os) (L:=L)))
    (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hDistinct : (cs.map Call.root).Nodup)
    (hDepth : ∀ c ∈ cs, fuel + c.history.back.length ≤ L+1)
    (hRoots : ∀ c ∈ cs, coversFocus seen (physicalCall c).focus)
    (hRootDis : ∀ c ∈ cs, ∀ d ∈ cs, c ≠ d → Disjoint (physicalCall c).focus (physicalCall d).focus)
    (hZero : extraSnapshot (actualPresentation Root g os L hinit) seed seen
      (timedBook get catalog nextCall fuel t cs).1 = ∅) :
    NoConflict (fun o : AddrX (Root:=Root) (g:=g) (os:=os) (L:=L) => o.2.1)
      ((Eager.book (catalog ∘ nextCall) fuel (cs.map fun c => (t,catalog c))).run get).1 := by
  let P := actualPresentation Root g os L hinit
  have hPhysical := zero_extra_physical_reads_unique P
    (fun T hT e he => List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he)))
    (timedBook_safe P get fuel t cs seen hRoots)
    (timedBook_causal get catalog nextCall fuel t cs ({c | c ∈ cs},∅) fun _ hm => hm)
    hCanon hSeed (fun c o ho => hEnabled o.2.1 (P.sound c o ho).1)
    (by
      intro c o p ho hp he
      have h1 := (catalog_mem.mp ho).1.trans (catalog_mem.mp hp).1.symm
      exact Prod.ext h1 (Subtype.ext he))
    hRoots hRootDis hZero (timed_canonical_book_nodup get fuel t cs hDistinct hDepth)
  have hRead := congrArg Prod.fst (timedBook_reads get catalog nextCall fuel t cs)
  rw [← hRead]
  intro o ho p hp hKind
  obtain ⟨c,hc⟩ := mem_reads_iff.mp ho
  obtain ⟨d,hd⟩ := mem_reads_iff.mp hp
  exact congrArg Prod.snd (hPhysical c o d p hc hd hKind)

end Canonical
end JSP960.BookJointSurvival.Timeline
