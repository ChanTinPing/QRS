module

public import BookSingleSurvivalChronological
@[expose] public section

/-!
# First-defect witnesses for the actual one-root and two-root canonical scanner

The typed replay erases to the original complete instrumented tape. It
does not change, delete, sort or add actual events; its only extra data
are already proved catalog legality and focus geometry.
-/
namespace JSP960.BookSingleSurvival.CanonicalDefect
open TerminalInvariants RemovalProcess Catalog Eager Visits VisitUnique SeedAndAncestors TapeSupport
open BirthLedger OwnerLedger Chronological
open JSP960.BookJointSurvival
open scoped List
universe u v
noncomputable section

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}

def Legal (o : Address Root g os L) : Prop :=
  o ∈ catalog o.1 ∧ Regular (physicalCall o.1)

abbrev Op (Root : Type u) (g : Graph) (os : List Offer) (L : Nat) :=
  {o : Address Root g os L // Legal o}

def onePivot (o : Op Root g os L) : Edge :=
  Classical.choose (focus_pivot_unique o.2.2 (catalog_mem.mp o.2.1).2)

theorem pivot_mem (o : Op Root g os L) :
    onePivot o ∈ faceEdges o.1.2.1 ∩ (physicalCall o.1.1).focus :=
  (Classical.choose_spec (focus_pivot_unique o.2.2 (catalog_mem.mp o.2.1).2)).1

theorem pivot_single (o : Op Root g os L) :
    faceEdges o.1.2.1 ∩ (physicalCall o.1.1).focus = {onePivot o} :=
  Finset.eq_singleton_iff_unique_mem.mpr (Classical.choose_spec
    (focus_pivot_unique o.2.2 (catalog_mem.mp o.2.1).2))

/-- A new canonical physical focus is exactly the two non-pivot
triangle resources. -/
theorem new_focus_exact (hinit : ∀ T ∈ os, Eligible g T) (o : Op Root g os L) :
    (physicalCall (nextCall o.1)).focus = faceEdges o.1.2.1 \ {onePivot o} := by
  let P := actualPresentation Root g os L hinit
  have hp : (physicalCall (nextCall o.1)).focus =
      faceEdges o.1.2.1 \ (physicalCall o.1.1).focus := P.childFocus o.1.1 o.1 o.2.1
  rw [hp]
  ext e
  by_cases he : e ∈ faceEdges o.1.2.1
  · have hmem : e ∈ (physicalCall o.1.1).focus ↔ e = onePivot o := by
      rw [← Finset.mem_singleton, ← pivot_single, Finset.mem_inter]
      tauto
    simp only [Finset.mem_sdiff, Finset.mem_singleton, hmem]
  · simp [Finset.mem_sdiff, he]

/-- Exact call geometry, including the no-immediate-parent convention
in the canonical catalog. -/
def spec (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L → Prop) :
    Spec (Op Root g os L) (Call Root g os L) where
  kind := fun o => o.1.2.1
  ownerCall := fun o => o.1.1
  nextCall := fun o => nextCall o.1
  pivot := onePivot
  pivotFace := fun o => (Finset.mem_inter.mp (pivot_mem o)).1
  uniq := fun o p hc hk => Subtype.ext (Prod.ext hc (Subtype.ext hk))
  omitsParent := by
    intro o p hc hKind
    have hp := (catalog_mem.mp p.2.1).2
    apply hp.1
    rw [← hc]
    change some p.1.2.1 = some o.1.2.1
    exact congrArg some hKind.symm
  H := g.toFinset
  focus := fun c => (physicalCall c).focus
  root := roots
  pivotIn := fun o => (Finset.mem_inter.mp (pivot_mem o)).2
  childFocus := new_focus_exact hinit
  live := by
    classical
    intro o e he
    exact List.mem_toFinset.mpr (eligible_iff_edges.mp
      (hinit o.1.2.1 (List.mem_toFinset.mp o.1.2.2)) e (mem_faceEdges.mp he))

def erase : Event (Op Root g os L) → Event (Address Root g os L)
  | .read o => .read o.1
  | .enter o => .enter o.1

theorem erase_injective : Function.Injective (erase (Root:=Root) (g:=g) (os:=os) (L:=L)) := by
  intro a b h
  cases a <;> cases b <;> simp [erase] at h ⊢ <;> simpa only [Subtype.ext_iff] using h

def liftEvent (e : Event (Address Root g os L)) (h : Legal e.address) :
    Event (Op Root g os L) :=
  match e with
  | .read o => .read ⟨o,h⟩
  | .enter o => .enter ⟨o,h⟩

def lift (tr : List (Event (Address Root g os L))) (h : ∀ e ∈ tr, Legal e.address) :
    List (Event (Op Root g os L)) := List.pmap liftEvent tr h

@[simp] theorem erase_lift (tr : List (Event (Address Root g os L)))
    (h : ∀ e ∈ tr, Legal e.address) : (lift tr h).map erase = tr := by
  rw [lift,List.map_pmap]
  convert List.pmap_eq_map (f:=id) h using 1
  · congr
    ext e he
    cases e <;> rfl
  · simp

theorem erase_address (e : Event (Op Root g os L)) : (erase e).address = e.address.1 := by
  cases e <;> rfl

theorem words_map_erase (tr : List (Event (Op Root g os L))) :
    words (tr.map erase) = (words tr).map Subtype.val := by
  induction tr with
  | nil => rfl
  | cons e ts ih => cases e <;> simp [erase,ih]

theorem lift_noRepeat_iff (tr : List (Event (Address Root g os L)))
    (h : ∀ e ∈ tr, Legal e.address)
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L → Prop) :
    NoConflict (spec hinit roots).kind (words (lift tr h)) ↔
      NoConflict (fun o : Address Root g os L => o.2.1) (words tr) := by
  have he := words_map_erase (lift tr h)
  rw [erase_lift] at he
  rw [he]
  constructor
  · intro hh p hp q hq hKind
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    exact congrArg Subtype.val (hh a ha b hb hKind)
  · intro hh p hp q hq hKind
    exact Subtype.ext (hh p.1 (List.mem_map.mpr ⟨p,hp,rfl⟩)
      q.1 (List.mem_map.mpr ⟨q,hq,rfl⟩) hKind)

def RawSupport (roots : Call Root g os L → Prop) (tr : List (Event (Address Root g os L))) : Prop :=
  ∀ pre e post, tr = pre ++ e :: post → roots e.address.1 ∨
    ∃ p, .enter p ∈ pre ∧ nextCall p = e.address.1

theorem supported_lift (roots : Call Root g os L → Prop)
    (tr : List (Event (Address Root g os L))) (h : ∀ e ∈ tr, Legal e.address)
    (hinit : ∀ T ∈ os, Eligible g T) (hRaw : RawSupport roots tr) :
    Supported (spec hinit roots) (lift tr h) := by
  intro pre e post hs
  have he := congrArg (List.map erase) hs
  rw [erase_lift,List.map_append,List.map_cons] at he
  rcases hRaw (pre.map erase) (erase e) (post.map erase) he with hr | ⟨p,hp,hNext⟩
  · left
    change roots e.address.1.1
    simpa only [erase_address] using hr
  · obtain ⟨q,hq,hqEq⟩ := List.mem_map.mp hp
    cases q with
    | read z => simp [erase] at hqEq
    | enter z =>
      have hev : z.1 = p := Event.enter.inj hqEq
      exact Or.inr ⟨z,hq,by simpa only [spec, ← hev, erase_address] using hNext⟩

/-- Exact same scanner; any loss can be charged to the indicated seed
edge or to a concrete earlier-prefix birth certificate. -/
theorem canonical_supported_first_defect
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L → Prop)
    (tr : List (Event (Address Root g os L))) (h : ∀ e ∈ tr, Legal e.address)
    (hs : RawSupport roots tr) (hn : tr.Nodup)
    (seed : Finset Edge) (known : Finset Nat)
    (hCanon : ∀ e ∈ seed, e.1 < e.2)
    (hKnown : ∀ e ∈ seed, e.1 ∈ known ∧ e.2 ∈ known)
    (hSeed : seed ⊆ g.toFinset) (hTF : ∀ t : Offer, ¬faceEdges t ⊆ seed)
    (owner : Edge → Call Root g os L)
    (hRoot : ∀ c, roots c → ∀ e ∈ (physicalCall c).focus, e ∈ seed ∧ owner e = c) :
    NoConflict (fun o : Address Root g os L => o.2.1) (words tr) ∨
      (∃ x ∈ known, ∃ y ∈ known, x ≠ y ∧ edge x y ∈ g.toFinset ∧ edge x y ∉ seed) ∨
      ∃ (pre : List (Event (Op Root g os L))) (o : Op Root g os L)
        (post : List (Event (Op Root g os L))), tr = pre.map erase ++ .enter o.1 :: post.map erase ∧
        Nonempty (ExtraAt (spec hinit roots) pre.reverse o) := by
  have hLiftUnique : (lift tr h).Nodup := List.Nodup.of_map erase (by
    rw [erase_lift]; exact hn)
  rcases first_defect_or_no_repeat (spec hinit roots) (lift tr h)
    (supported_lift roots tr h hinit hs) hLiftUnique seed known hCanon hKnown hSeed hTF owner hRoot with
    hh | hh | ⟨pre,o,post,hs,hx⟩
  · exact Or.inl ((lift_noRepeat_iff tr h hinit roots).mp hh)
  · exact Or.inr (Or.inl hh)
  · have he := congrArg (List.map erase) hs
    rw [erase_lift,List.map_append,List.map_cons] at he
    exact Or.inr (Or.inr ⟨pre,o,post,he,hx⟩)

section RootReplays
variable {V : Type v} [LinearOrder V]

/-- A collector over an actual book's one-root or two-root transcript.
The extra at a birth is reported with the *actual* erased split. -/
def Outcome (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L → Prop)
    (tr : List (Event (Address Root g os L))) (seed : Finset Edge) (known : Finset Nat) : Prop :=
    NoConflict (fun o : Address Root g os L => o.2.1) (words tr) ∨
      (∃ x ∈ known, ∃ y ∈ known, x ≠ y ∧ edge x y ∈ g.toFinset ∧ edge x y ∉ seed) ∨
      ∃ (pre : List (Event (Op Root g os L))) (o : Op Root g os L)
        (post : List (Event (Op Root g os L))), tr = pre.map erase ++ .enter o.1 :: post.map erase ∧
        Nonempty (ExtraAt (spec hinit roots) pre.reverse o)

theorem single_actual_first_defect
    (hinit : ∀ T ∈ os, Eligible g T) (c : Call Root g os L) (hc : Regular (physicalCall c))
    (fuel : Nat) (t : V) (get : Address Root g os L → V)
    (hab : fuel + c.history.back.length ≤ L+1)
    (seed : Finset Edge) (known : Finset Nat)
    (hCanon : ∀ e ∈ seed, e.1 < e.2)
    (hKnown : ∀ e ∈ seed, e.1 ∈ known ∧ e.2 ∈ known)
    (hSeed : seed ⊆ g.toFinset) (hTF : ∀ t : Offer, ¬faceEdges t ⊆ seed)
    (owner : Edge → Call Root g os L)
    (hRoot : ∀ e ∈ (physicalCall c).focus, e ∈ seed ∧ owner e = c) :
    Outcome hinit (· = c) (canonicalVisits c fuel t get).1 seed known := by
  let tr := (canonicalVisits c fuel t get).1
  have hs : RawSupport (· = c) tr :=
    fun _ _ _ h => (single_replay_admits_actual_prefix hinit c hc fuel t get hab h).2
  exact canonical_supported_first_defect hinit (· = c) tr
    (event_catalog_regular hinit c hc fuel t get) hs (canonicalVisits_nodup c fuel t get hab)
    seed known hCanon hKnown hSeed hTF owner (by intro d hd; subst d; exact hRoot)

theorem pair_actual_first_defect
    (hinit : ∀ T ∈ os, Eligible g T) (c d : Call Root g os L)
    (hc : Regular (physicalCall c)) (hd : Regular (physicalCall d))
    (fuel : Nat) (t u : V) (get : Address Root g os L → V)
    (hab : fuel + c.history.back.length ≤ L+1) (hbd : fuel + d.history.back.length ≤ L+1)
    (hroot : c.root ≠ d.root)
    (seed : Finset Edge) (known : Finset Nat)
    (hCanon : ∀ e ∈ seed, e.1 < e.2)
    (hKnown : ∀ e ∈ seed, e.1 ∈ known ∧ e.2 ∈ known)
    (hSeed : seed ⊆ g.toFinset) (hTF : ∀ t : Offer, ¬faceEdges t ⊆ seed)
    (owner : Edge → Call Root g os L)
    (hRootC : ∀ e ∈ (physicalCall c).focus, e ∈ seed ∧ owner e = c)
    (hRootD : ∀ e ∈ (physicalCall d).focus, e ∈ seed ∧ owner e = d) :
    Outcome hinit (fun x => x = c ∨ x = d)
      ((canonicalVisits c fuel t get).1 ++ (canonicalVisits d fuel u get).1) seed known := by
  let tr := (canonicalVisits c fuel t get).1 ++ (canonicalVisits d fuel u get).1
  have hs : RawSupport (fun x => x = c ∨ x = d) tr := by
    intro pre e post h
    rcases (pair_of_replays_admits_actual_prefix hinit c d hc hd fuel t u get hab hbd hroot h).2 with
      hx | hx | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  have hl : ∀ e ∈ tr, Legal e.address := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact event_catalog_regular hinit c hc fuel t get e he
    · exact event_catalog_regular hinit d hd fuel u get e he
  apply canonical_supported_first_defect hinit (fun x => x = c ∨ x = d) tr hl
    hs (two_canonical_replays_nodup c d fuel t u get hab hbd hroot)
    seed known hCanon hKnown hSeed hTF owner
  intro a ha
  rcases ha with rfl | rfl
  · exact hRootC
  · exact hRootD

end RootReplays

end
end JSP960.BookSingleSurvival.CanonicalDefect
