module

public import BookSingleSurvivalCatalog
@[expose] public section

/-!
# Canonical eager log replay, block-locality, and the positive event

Every eager read belongs to a hypothetical local first-level replay, even
if its candidate was never traversed. Up to the deterministic depth cap the
whole replay stays in one first-level coordinate block. The actual ideal
positive event is the intersection of the local candidate-failure tests.
A first-repeat certificate can therefore use two fixed local replays.
-/

namespace JSP960.BookSingleSurvival.Replay

open TerminalInvariants RemovalProcess Eager Catalog

universe u v w z

section Program

variable {O : Type u} {V : Type v} {A : Type w}

/-- A deterministic adaptive program is unchanged when all values read on
its first execution are left alone. The two tapes need not agree anywhere
else. -/
theorem run_congr_of_reads (P : Program O V A) (g₁ g₂ : O → V)
    (h : ∀ o ∈ (P.run g₁).1, g₁ o = g₂ o) :
    P.run g₁ = P.run g₂ := by
  induction P with
  | stop a => rfl
  | ask o c ih =>
    have ho : g₁ o = g₂ o := h o (by simp [Program.run])
    have htail := ih (g₁ o) (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [Program.run, ← ho]
    rw [htail]

variable [LinearOrder V]

theorem tryChronological_trace_cover (call : O → V → Program O V Bool)
    (t : V) (ord : List (O × V)) (get : O → V) (q : O)
    (hq : q ∈ ((tryChronological call t ord).run get).1) :
    ∃ pair ∈ ord, q ∈ ((call pair.1 pair.2).run get).1 := by
  induction ord with
  | nil => simp [tryChronological, Program.run] at hq
  | cons pair rest ih =>
    rcases pair with ⟨o, v⟩
    by_cases hv : v < t
    · have h : q ∈ ((call o v).run get).1 ++
          ((if ((call o v).run get).2 then Program.stop false
            else tryChronological call t rest).run get).1 := by
        simpa [tryChronological, hv, run_bind] using hq
      rcases List.mem_append.mp h with hf | hf
      · exact ⟨(o, v), List.mem_cons_self, hf⟩
      · cases hchild : ((call o v).run get).2
        · have ht : q ∈ ((tryChronological call t rest).run get).1 := by simpa [hchild] using hf
          obtain ⟨p, hp, hq'⟩ := ih ht
          exact ⟨p, List.mem_cons_of_mem _ hp, hq'⟩
        · simp [hchild, Program.run] at hf
    · obtain ⟨p, hp, hq'⟩ := ih (by simpa [tryChronological, hv] using hq)
      exact ⟨p, List.mem_cons_of_mem _ hp, hq'⟩

/-- A read from the eager step is a candidate-clock read or belongs to a
hypothetical child replay for some candidate. -/
theorem eagerStep_trace_cover (call : O → V → Program O V Bool)
    (t : V) (os : List O) (get : O → V) (q : O)
    (hq : q ∈ ((eagerStep call t os).run get).1) :
    q ∈ os ∨ ∃ o ∈ os, q ∈ ((call o (get o)).run get).1 := by
  rw [eagerStep, run_readAll] at hq
  rcases List.mem_append.mp hq with h | h
  · exact Or.inl h
  · obtain ⟨p, hp, hq'⟩ := tryChronological_trace_cover _ _ _ _ _ h
    have hperm := List.mergeSort_perm (os.map (fun o => (o, get o)))
      (fun x y => decide (x.2 ≤ y.2))
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hp)
    exact Or.inr ⟨o, ho, hq'⟩

theorem book_trace_cover (children : O → List O)
    (fuel : Nat) (roots : List (V × List O)) (get : O → V) (q : O)
    (hq : q ∈ ((book children fuel roots).run get).1) :
    ∃ root ∈ roots, q ∈ ((scanner children fuel root.1 root.2).run get).1 := by
  induction roots with
  | nil => simp [book, Program.run] at hq
  | cons root rest ih =>
    rcases root with ⟨t, os⟩
    have h : q ∈ ((scanner children fuel t os).run get).1 ++
        ((if ((scanner children fuel t os).run get).2 then book children fuel rest
          else Program.stop false).run get).1 := by
      simpa [book, run_bind] using hq
    rcases List.mem_append.mp h with hf | hf
    · exact ⟨(t, os), List.mem_cons_self, hf⟩
    · cases hchild : ((scanner children fuel t os).run get).2
      · simp [hchild, Program.run] at hf
      · obtain ⟨p, hp, hq'⟩ := ih (by simpa [hchild] using hf)
        exact ⟨p, List.mem_cons_of_mem _ hp, hq'⟩

end Program

section Canonical
noncomputable section
variable {Root : Type u} {V : Type v} [LinearOrder V]
variable {g : Graph} {os : List Offer} {L : Nat}

def callScan (c : Call Root g os L) (fuel : Nat) (t : V) :
    Program (Address Root g os L) V Bool :=
  scanner (fun o => catalog (nextCall o)) fuel t (catalog c)

/-- Every eager read in a concrete scan really has a bounded occurrence
path below that call, rather than an arbitrary off-tree address. -/
theorem scanner_read_path (c : Call Root g os L) (fuel : Nat) (t : V)
    (get : Address Root g os L → V) (q : Address Root g os L)
    (hq : q ∈ ((callScan c fuel t).run get).1) :
    ∃ path : List (OfferType os), path.length < fuel ∧ q.1 = follow c path := by
  induction fuel generalizing c t with
  | zero => simp [callScan, scanner, Program.run] at hq
  | succ j ih =>
    change q ∈ ((eagerStep (fun o v => callScan (nextCall o) j v) t (catalog c)).run get).1 at hq
    rcases eagerStep_trace_cover _ _ _ _ _ hq with h | ⟨o, ho, ht⟩
    · exact ⟨[], by simp, catalog_mem.mp h |>.1⟩
    · obtain ⟨path, hp, he⟩ := ih (nextCall o) (get o) ht
      obtain ⟨owner, T⟩ := o
      have howner : owner = c := (catalog_mem.mp ho).1
      subst owner
      exact ⟨T :: path, Nat.succ_lt_succ hp, he⟩

/-- Local first-level replay reads the root candidate itself, and then
hypothetically evaluates the subtree at that candidate's own clock. -/
def localReplay (o : Address Root g os L) (fuel : Nat)
    (get : Address Root g os L → V) : List (Address Root g os L) :=
  o :: ((callScan (nextCall o) fuel (get o)).run get).1

theorem localReplay_owner (tag : Root) (focus : Finset (HostEdge g))
    (T : OfferType os) (fuel : Nat) (hfuel : fuel ≤ L)
    (get : Address Root g os L → V) (q : Address Root g os L)
    (hq : q ∈ localReplay (rootCall tag focus, T) fuel get) :
    firstBlock q = (tag, some T) := by
  rcases List.mem_cons.mp hq with rfl | hh
  · rfl
  · obtain ⟨path, hp, hq⟩ := scanner_read_path _ _ _ _ _ hh
    obtain ⟨cq, U⟩ := q
    change cq = follow (nextCall (rootCall tag focus, T)) path at hq
    subst cq
    exact firstBlock_preserved_after_first tag focus T U path (by
      simp
      omega)

/-- A first-level replay is a function of its own block coordinates:
changing any other blocks leaves both the visited log and its survival
answer unchanged. -/
theorem localReplay_congr (tag : Root) (focus : Finset (HostEdge g))
    (T : OfferType os) (fuel : Nat) (hfuel : fuel ≤ L)
    (g₁ g₂ : Address Root g os L → V)
    (he : ∀ q, firstBlock q = (tag, some T) → g₁ q = g₂ q) :
    let o : Address Root g os L := (rootCall tag focus, T)
    localReplay o fuel g₁ = localReplay o fuel g₂ ∧
      (callScan (nextCall o) fuel (g₁ o)).run g₁ =
      (callScan (nextCall o) fuel (g₂ o)).run g₂ := by
  dsimp only
  let o : Address Root g os L := (rootCall tag focus, T)
  have ho : g₁ o = g₂ o := he o rfl
  have hrun := run_congr_of_reads (callScan (nextCall o) fuel (g₁ o)) g₁ g₂
    (fun q hq => he q (localReplay_owner tag focus T fuel hfuel g₁ q
      (List.mem_cons_of_mem _ hq)))
  have h' : (callScan (nextCall o) fuel (g₁ o)).run g₁ =
      (callScan (nextCall o) fuel (g₂ o)).run g₂ := hrun.trans (by rw [ho])
  constructor
  · change o :: ((callScan (nextCall o) fuel (g₁ o)).run g₁).1 =
      o :: ((callScan (nextCall o) fuel (g₂ o)).run g₂).1
    rw [h']
  · exact h'

/-- The book-wide roots, all inspected at the common terminal cutoff. -/
def rootInput (tags : List Root) (focus : Root → Finset (HostEdge g)) (t : V) :
    List (V × List (Address Root g os L)) :=
  tags.map (fun tag => (t, catalog (rootCall tag (focus tag))))

/-- Every read of a genuine eager log, including the commands read in
a candidate list before sorting, is covered by a canonical local replay. -/
theorem canonical_book_read_replay
    (tags : List Root) (focus : Root → Finset (HostEdge g)) (t : V) (fuel : Nat)
    (get : Address Root g os L → V) (q : Address Root g os L)
    (hq : q ∈ ((book (fun o => catalog (nextCall o)) (fuel + 1)
      (rootInput tags focus t)).run get).1) :
    ∃ r ∈ tags, ∃ T : OfferType os,
      q ∈ localReplay (rootCall r (focus r), T) fuel get := by
  obtain ⟨root, hroot, hr⟩ := book_trace_cover _ _ _ _ _ hq
  obtain ⟨r, hrt, rfl⟩ := List.mem_map.mp hroot
  change q ∈ ((eagerStep (fun o v => callScan (nextCall o) fuel v)
      t (catalog (rootCall r (focus r)))).run get).1 at hr
  rcases eagerStep_trace_cover _ _ _ _ _ hr with hc | ⟨o, ho, hdesc⟩
  · obtain ⟨cq, T⟩ := q
    have he := (catalog_mem.mp hc).1
    change cq = rootCall r (focus r) at he
    subst cq
    exact ⟨r, hrt, T, List.mem_cons_self⟩
  · obtain ⟨co, T⟩ := o
    have he := (catalog_mem.mp ho).1
    change co = rootCall r (focus r) at he
    subst co
    exact ⟨r, hrt, T, List.mem_cons_of_mem _ hdesc⟩

/-- Book positivity is exactly the conjunction of separate candidate
failure tests. A candidate at/after the top threshold causes no deletion;
otherwise its own block decides its child outcome. -/
theorem canonical_book_positive_iff
    (tags : List Root) (focus : Root → Finset (HostEdge g)) (t : V) (fuel : Nat)
    (get : Address Root g os L → V) :
    ((book (fun o => catalog (nextCall o)) (fuel + 1)
      (rootInput tags focus t)).run get).2 = true ↔
      ∀ r ∈ tags, ∀ o ∈ catalog (rootCall r (focus r)),
        get o < t → ((callScan (nextCall o) fuel (get o)).run get).2 = false := by
  rw [book_survives_iff]
  simp only [rootInput, List.forall_mem_map, scanner_succ_survives_iff, callScan]

/-- A genuine conflict is contained in the read sets of these two
hypothetical replays. Their ownership may coincide (one block). -/
theorem canonical_conflict_has_two_replays
    (tags : List Root) (focus : Root → Finset (HostEdge g)) (t : V) (fuel : Nat)
    (get : Address Root g os L → V)
    (hb : ¬NoConflict (fun (o : Address Root g os L) => o.2.1)
      ((book (fun o => catalog (nextCall o)) (fuel + 1)
        (rootInput tags focus t)).run get).1) :
    ∃ r ∈ tags, ∃ s ∈ tags, ∃ T U : OfferType os,
      ∃ a ∈ localReplay (rootCall r (focus r), T) fuel get,
      ∃ d ∈ localReplay (rootCall s (focus s), U) fuel get,
        a.2.1 = d.2.1 ∧ a ≠ d := by
  classical
  unfold NoConflict at hb
  push Not at hb
  obtain ⟨a, ha, d, hd, hk, hne⟩ := hb
  obtain ⟨r, hr, T, h₁⟩ := canonical_book_read_replay tags focus t fuel get a ha
  obtain ⟨s, hs, U, h₂⟩ := canonical_book_read_replay tags focus t fuel get d hd
  exact ⟨r, hr, s, hs, T, U, a, h₁, d, h₂, hk, hne⟩

end

end Canonical

end JSP960.BookSingleSurvival.Replay
