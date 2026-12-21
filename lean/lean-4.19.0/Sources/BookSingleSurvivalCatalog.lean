module

public import BookSingleSurvivalActual
public import Mathlib.Data.Fintype.Powerset
@[expose] public section

/-!
# A finite occurrence-address presentation for a fixed host

A logical address is a root tag, the ordered ancestral physical choices,
and the physical candidate at the current call. Distinct address histories
must not be identified merely because their recent physical focus is the
same. The history is capped solely to make the universal type finite;
no wrap/truncation is used on a path within the configured depth.

Current physical focus and local omitted parent are explicitly stored.
Catalog membership is exact for the offered host triangles.
-/

namespace JSP960.BookSingleSurvival.Catalog

open TerminalInvariants RemovalProcess Actual

universe u

noncomputable section

local instance : DecidableEq Offer := Classical.decEq _
local instance : BEq Edge := instBEqOfDecidableEq

structure History (T : Type u) (L : Nat) where
  back : List T
  bounded : back.length ≤ L

def History.empty {T : Type u} (L : Nat) : History T L :=
  ⟨[], by simp⟩

def History.push {T : Type u} {L : Nat} (h : History T L) (a : T) :
    History T L :=
  ⟨(a :: h.back).take L, List.length_take_le _ _⟩

theorem History.push_back_of_lt {T : Type u} {L : Nat}
    (h : History T L) (a : T) (hd : h.back.length < L) :
    (h.push a).back = a :: h.back := by
  exact List.take_of_length_le (by simpa using hd)

private def History.toArray {T : Type u} {L : Nat} (h : History T L) :
    Fin L → Option T := fun i => h.back[i.val]?

private theorem History.toArray_injective {T : Type u} {L : Nat} :
    Function.Injective (History.toArray (T := T) (L := L)) := by
  intro a b hab
  suffices h : a.back = b.back by
    cases a
    cases b
    congr
  apply List.ext_getElem?
  intro i
  by_cases hi : i < L
  · exact congrFun hab ⟨i, hi⟩
  · rw [List.getElem?_eq_none (by have := a.bounded; omega),
        List.getElem?_eq_none (by have := b.bounded; omega)]

instance {T : Type u} [Fintype T] (L : Nat) : Fintype (History T L) :=
  Fintype.ofInjective History.toArray History.toArray_injective

abbrev HostEdge (g : Graph) := {e : Edge // e ∈ g.toFinset}
abbrev OfferType (os : List Offer) := {T : Offer // T ∈ os.toFinset}

/-- Root identity persists in every descendant, even for two roots sharing
graph vertices or a physical candidate label. -/
structure Call (Root : Type u) (g : Graph) (os : List Offer) (L : Nat) where
  root : Root
  history : History (OfferType os) L
  focus : Finset (HostEdge g)
  parent : Option (OfferType os)

instance {Root : Type u} [Fintype Root] {g : Graph} {os : List Offer} {L : Nat} :
    Fintype (Call Root g os L) :=
  Fintype.ofInjective
    (fun c : Call Root g os L => (c.root, c.history, c.focus, c.parent))
    (by intro a b h; cases a; cases b; simpa only [Prod.mk.injEq, Call.mk.injEq] using h)

abbrev Address (Root : Type u) (g : Graph) (os : List Offer) (L : Nat) :=
  Call Root g os L × OfferType os

def rootCall {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
    (root : Root) (focus : Finset (HostEdge g)) : Call Root g os L :=
  ⟨root, History.empty L, focus, none⟩

def physicalFocus {g : Graph} (focus : Finset (HostEdge g)) : Finset Edge :=
  focus.map ⟨Subtype.val, Subtype.val_injective⟩

def physicalCall {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
    (c : Call Root g os L) : FocusCall :=
  ⟨physicalFocus c.focus, c.parent.map Subtype.val⟩

private theorem focusInHost {g : Graph} (s : Finset (HostEdge g))
    (e : Edge) (he : e ∈ physicalFocus s) : e ∈ g := by
  obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp he
  exact List.mem_toFinset.mp f.2

/-- The finite set of genuine host candidates at this call, using any one
fixed enumeration of that set for the eager exposure order. -/
def catalog {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
    (c : Call Root g os L) : List (Address Root g os L) := by
  classical
  exact ((Finset.univ.toList : List (OfferType os)).filter
    (fun T => decide (candidate (physicalCall c).focus (physicalCall c).parent T.1))).map
      (fun T => (c, T))

def nextCall {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
    (o : Address Root g os L) : Call Root g os L := by
  classical
  exact ⟨o.1.root, o.1.history.push o.2,
    Finset.univ.filter (fun e : HostEdge g => e.1 ∈ o.2.1.edges ∧
      e.1 ∉ physicalFocus o.1.focus), some o.2⟩

theorem catalog_mem {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
    {c : Call Root g os L} {o : Address Root g os L} :
    o ∈ catalog c ↔ o.1 = c ∧ candidate (physicalCall c).focus (physicalCall c).parent o.2.1 := by
  classical
  rcases o with ⟨a, T⟩
  simp only [catalog, List.mem_map, List.mem_filter, Finset.mem_toList,
    Finset.mem_univ, true_and, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨S, hS, rfl, rfl⟩
    exact ⟨rfl, hS⟩
  · rintro ⟨rfl, hT⟩
    exact ⟨T, hT, rfl, rfl⟩

private theorem next_physical_focus {Root : Type u} {g : Graph}
    {os : List Offer} {L : Nat} (hinit : ∀ T ∈ os, Eligible g T)
    (o : Address Root g os L) :
    physicalFocus (nextCall o).focus =
      o.2.1.edges.toFinset \ physicalFocus o.1.focus := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp he
    have h' : q.1 ∈ o.2.1.edges ∧ q.1 ∉ physicalFocus o.1.focus := by
      simpa [nextCall] using hq
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr h'.1, h'.2⟩
  · intro he
    obtain ⟨heT, heF⟩ := Finset.mem_sdiff.mp he
    have he' : e ∈ o.2.1.edges := List.mem_toFinset.mp heT
    have hg : e ∈ g := eligible_iff_edges.mp (hinit _ (List.mem_toFinset.mp o.2.2)) e he'
    let q : HostEdge g := ⟨e, List.mem_toFinset.mpr hg⟩
    apply Finset.mem_map.mpr
    exact ⟨q, by simpa [nextCall, q] using And.intro he' heF, rfl⟩

/-- Concrete finite candidate presentation meeting the actual scan's
soundness, completeness, focus, and parent requirements. -/
def actualPresentation (Root : Type u) (g : Graph) (os : List Offer) (L : Nat)
    (hinit : ∀ T ∈ os, Eligible g T) :
    Presentation (Address Root g os L) (Call Root g os L) g os where
  data := physicalCall
  kind := fun o => o.2.1
  next := nextCall
  catalog := catalog
  focusInHost := fun c => focusInHost c.focus
  sound := fun c o ho => ⟨List.mem_toFinset.mp o.2.2, (catalog_mem.mp ho).2⟩
  complete := by
    intro c T ht hc
    let o : Address Root g os L := (c, ⟨T, List.mem_toFinset.mpr ht⟩)
    exact ⟨o, catalog_mem.mpr ⟨rfl, hc⟩, rfl⟩
  childFocus := by
    intro c o ho
    have he := (catalog_mem.mp ho).1
    change physicalFocus (nextCall o).focus = o.2.1.edges.toFinset \ physicalFocus c.focus
    rw [next_physical_focus hinit o, he]
  childParent := by
    intros
    rfl

/-- Follow a sequence of labels through the universal occurrence table.
The host validity of a particular path is a separate condition on the
catalog memberships; its address encoding needs no such condition. -/
def follow {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
    (c : Call Root g os L) (q : List (OfferType os)) : Call Root g os L :=
  q.foldl (fun c T => nextCall (c, T)) c

theorem follow_history {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
    (c : Call Root g os L) (q : List (OfferType os))
    (h : q.length + c.history.back.length ≤ L) :
    (follow c q).history.back = q.reverse ++ c.history.back := by
  induction q generalizing c with
  | nil => simp [follow]
  | cons T qs ih =>
    have hlt : c.history.back.length < L := by simp at h; omega
    have hpush : (nextCall (c, T)).history.back = T :: c.history.back :=
      History.push_back_of_lt _ _ hlt
    have h' : qs.length + (nextCall (c, T)).history.back.length ≤ L := by
      rw [hpush]
      simp at h ⊢
      omega
    change (follow (nextCall (c, T)) qs).history.back = (T :: qs).reverse ++ c.history.back
    rw [ih _ h', hpush]
    simp [List.reverse_cons, List.append_assoc]

/-- For the same root and within the depth budget, equal logical
addresses imply equal ancestries and equal current physical type. -/
theorem distinct_paths_have_distinct_addresses
    {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
    (root : Root) (focus : Finset (HostEdge g))
    (a b : List (OfferType os)) (ha : a.length ≤ L) (hb : b.length ≤ L)
    (T U : OfferType os)
    (h : ((follow (rootCall (L := L) root focus) a), T) =
      ((follow (rootCall (L := L) root focus) b), U)) :
    a = b ∧ T = U := by
  have he := congrArg (fun o : Address Root g os L => o.1.history.back) h
  change (follow (rootCall (L := L) root focus) a).history.back =
    (follow (rootCall (L := L) root focus) b).history.back at he
  rw [follow_history _ _ (by simpa [rootCall, History.empty] using ha),
    follow_history _ _ (by simpa [rootCall, History.empty] using hb)] at he
  simp only [rootCall, History.empty, List.append_nil] at he
  exact ⟨List.reverse_inj.mp he, congrArg Prod.snd h⟩

theorem follow_root {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
    (c : Call Root g os L) (q : List (OfferType os)) :
    (follow c q).root = c.root := by
  induction q generalizing c with
  | nil => rfl
  | cons T qs ih =>
    change (follow (nextCall (c, T)) qs).root = c.root
    rw [ih]
    rfl

/-- The first-level owner is the root tag and oldest physical choice on
the path, including the current candidate for a root's own eager read. -/
def firstBlock {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
    (o : Address Root g os L) : Root × Option (OfferType os) :=
  (o.1.root, (o.2 :: o.1.history.back).getLast?)

theorem firstBlock_on_path {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
    (root : Root) (focus : Finset (HostEdge g)) (q : List (OfferType os))
    (hq : q.length ≤ L) (T : OfferType os) :
    firstBlock ((follow (rootCall (L := L) root focus) q), T) =
      (root, (q ++ [T]).head?) := by
  unfold firstBlock
  simp only [follow_root]
  rw [follow_history _ _ (by simpa [rootCall, History.empty] using hq)]
  change (root, (T :: (q.reverse ++ [])).getLast?) = (root, (q ++ [T]).head?)
  rw [List.append_nil]
  change (root, ([T].reverse ++ q.reverse).getLast?) = (root, (q ++ [T]).head?)
  rw [← List.reverse_append, List.getLast?_reverse]

/-- After the first selection in a root, every deeper occurrence keeps
that same first-level block owner; a root read owns itself directly. -/
theorem firstBlock_preserved_after_first
    {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
    (root : Root) (focus : Finset (HostEdge g))
    (first T : OfferType os) (q : List (OfferType os))
    (hq : (first :: q).length ≤ L) :
    firstBlock ((follow (rootCall (L := L) root focus) (first :: q)), T) =
      (root, some first) := by
  rw [firstBlock_on_path root focus _ hq T]
  rfl

end

end JSP960.BookSingleSurvival.Catalog
