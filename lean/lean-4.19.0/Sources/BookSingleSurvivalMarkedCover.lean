module

public import BookSingleSurvivalFixedGate
@[expose] public section

/-! # A genuine full-book repeat marks at most two original tips -/
namespace JSP960.BookSingleSurvival.MarkedCover

open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open Catalog Visits Eager Replay RareCover MarkedReplay SeedAndAncestors
open ActualSpines FixedGate CodeEvent BlockAssembly ConcreteBlocks
open scoped List ENNReal BigOperators
universe u
noncomputable section

variable {J : Type u} [Fintype J] [DecidableEq J]
variable {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _

abbrev Tags (J : Type u) := Bool × J

def allTags : List (Tags J) := Finset.univ.toList

/-- Both prescribed spokes of each of the one or two marked tips.
When the two tips coincide there are two unused duplicate indices. -/
def indexedRoots (r s : Tags J) (i : Fin 4) : Tags J :=
  (decide (i.1%2 = 1), if i.1 < 2 then r.2 else s.2)

-- The Boolean code is deliberately explicit; no comparison of host
-- vertices enters this bijection of role labels.
omit [Fintype J] [DecidableEq J] in
theorem indexed_first (r s : Tags J) :
    ∃ i, indexedRoots r s i = r := by
  obtain ⟨b,j⟩ := r
  cases b
  · exact ⟨0, by norm_num [indexedRoots]⟩
  · exact ⟨1, by norm_num [indexedRoots]⟩

omit [Fintype J] [DecidableEq J] in
theorem indexed_second (r s : Tags J) :
    ∃ i, indexedRoots r s i = s := by
  obtain ⟨b,j⟩ := s
  cases b
  · exact ⟨2, by norm_num [indexedRoots]⟩
  · refine ⟨3,?_⟩
    have h : ((3 : Fin 4):ℕ) = 3 := rfl
    norm_num [indexedRoots,h]

omit [DecidableEq J] in
theorem choose_distinct_readouts (focus : Tags J → Finset (HostEdge g))
    (fuel : ℕ) (t : ℝ) (get : Address (Tags J) g os L → ℝ)
    (hFail : ¬NoConflict (fun o : Address (Tags J) g os L => o.2.1)
      ((book (fun o => Catalog.catalog (nextCall o)) fuel (rootInput allTags focus t)).run get).1) :
    ∃ r s : Tags J, r ≠ s ∧
      ¬NoConflict (fun o : Address (Tags J) g os L => o.2.1)
        (words (trace (rootCall r (focus r)) (rootCall s (focus s)) fuel t t get)) := by
  obtain ⟨r,_,s,_,hh⟩ := book_conflict_root_subset allTags focus t fuel get hFail
  rcases hh with ⟨rfl,hSingle⟩ | ⟨hNe,hPair⟩
  · let s : Tags J := (!r.1,r.2)
    have hNe : r ≠ s := by
      intro h
      have he := congrArg Prod.fst h
      have hh : r.1 = !r.1 := he
      cases hR : r.1 <;> simp [hR] at hh
    refine ⟨r,s,hNe,?_⟩
    intro h
    apply hSingle
    intro x hx y hy he
    exact h x (by change x ∈ words (_++_); rw [words_append]; exact List.mem_append_left _ hx)
      y (by change y ∈ words (_++_); rw [words_append]; exact List.mem_append_left _ hy) he
  · exact ⟨r,s,hNe,hPair⟩

def realRootFocus (u v : Nat) (tip : J → Nat)
    (hBook : ∀ r, watchedEdge u v tip r ∈ g.toFinset) (r : Tags J) :
    Finset (HostEdge g) := {⟨watchedEdge u v tip r,hBook r⟩}

omit [Fintype J] [DecidableEq J] in
theorem marked_verts_card (u v : Nat) (huv : u ≠ v) (tip : J → Nat)
    (hInj : Function.Injective tip) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (T : Finset J) : (markedVerts u v tip T).card = T.card + 2 := by
  have hAway (x : Nat) (hx : x ∈ T.image tip) : x ≠ u ∧ x ≠ v := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact away i
  have hv : v ∉ T.image tip := fun h => (hAway v h).2 rfl
  have hu : u ∉ insert v (T.image tip) := by
    intro h
    rcases Finset.mem_insert.mp h with h|h
    · exact huv h
    · exact (hAway u h).1 rfl
  rw [markedVerts,Finset.card_insert_of_notMem hu,Finset.card_insert_of_notMem hv,
    Finset.card_image_of_injective _ hInj]

/-- A canonical enumeration of the marked seed labels indexed by only
three or four slots. It depends solely on the two chosen tips. -/
def markedLabels (u v : Nat) (huv : u ≠ v) (tip : J → Nat)
    (hInj : Function.Injective tip) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (T : Finset J) : Fin (T.card+2) → Nat := fun i =>
  ((Fintype.equivFin {x // x ∈ markedVerts u v tip T}).symm
    (Fin.cast (by rw [Fintype.card_coe,marked_verts_card u v huv tip hInj away T]) i)).1

omit [Fintype J] [DecidableEq J] in
theorem markedLabels_image (u v : Nat) (huv : u ≠ v) (tip : J → Nat)
    (hInj : Function.Injective tip) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (T : Finset J) : Finset.univ.image (markedLabels u v huv tip hInj away T) =
      markedVerts u v tip T := by
  classical
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ((Fintype.equivFin {x // x ∈ markedVerts u v tip T}).symm
      (Fin.cast _ i)).2
  · intro hx
    let e := Fintype.equivFin {x // x ∈ markedVerts u v tip T}
    let i : Fin (T.card+2) := Fin.cast (by
      rw [Fintype.card_coe,marked_verts_card u v huv tip hInj away T]) (e ⟨x,hx⟩)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simp [markedLabels,i,e]⟩

def markedPairEvent (u v : Nat) (huv : u ≠ v) (tip : J → Nat)
    (hInj : Function.Injective tip) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (hBook : ∀ r, watchedEdge u v tip r ∈ g.toFinset)
    (r s : Tags J) (fuel d n : ℕ) (hCap : fuel ≤ L+1) (t : ℝ) :
    Set (∀ i : Owner (Tags J) os, TapeAt (g:=g) (L:=L) i) :=
  let T : Finset J := {r.2,s.2}
  let seed := markedSeed u v tip T
  let U := markedVerts u v tip T
  let physical : Fin 4 → Finset Edge := fun i => {watchedEdge u v tip (indexedRoots r s i)}
  let focus := realRootFocus u v tip hBook
  let uLabels := markedLabels u v huv tip hInj away T
  {x | x ∈ LongBin.deepUnrestricted r focus fuel t d ∨
    x ∈ LongBin.deepUnrestricted s focus fuel t d ∨
    (∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ edge x y ∈ g.toFinset ∧ edge x y ∉ seed) ∨
    ∃ (a b c : Fin d) (code : Code n (T.card+2) a.1 b.1 c.1),
      x ∈ guardedEvent code physical seed uLabels (indexedRoots r s) focus fuel d hCap t}

theorem marked_pair_covers (u v : Nat) (huv : u ≠ v) (tip : J → Nat)
    (hInj : Function.Injective tip) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (hBook : ∀ r, watchedEdge u v tip r ∈ g.toFinset)
    (hinit : ∀ T ∈ os, Eligible g T) (r s : Tags J) (hNe : r ≠ s)
    (fuel d n : ℕ) (hCap : fuel ≤ L+1) (t : ℝ)
    (get : ∀ i : Owner (Tags J) os, TapeAt (g:=g) (L:=L) i)
    (hUnit : get ∈ LongBin.unitTapes)
    (hVert : ∀ T ∈ os, ∀ x ∈ faceVerts T, x < n)
    (hBad : ¬NoConflict (fun o : Address (Tags J) g os L => o.2.1)
      (words (trace (rootCall r (realRootFocus u v tip hBook r))
        (rootCall s (realRootFocus u v tip hBook s)) fuel t t (flatten firstBlock get)))) :
    get ∈ markedPairEvent u v huv tip hInj away hBook r s fuel d n hCap t := by
  let T : Finset J := {r.2,s.2}
  let seed := markedSeed u v tip T
  let U := markedVerts u v tip T
  let physical : Fin 4 → Finset Edge := fun i => {watchedEdge u v tip (indexedRoots r s i)}
  let focus := realRootFocus u v tip hBook
  let l : Call (Tags J) g os L := rootCall r (focus r)
  let rr : Call (Tags J) g os L := rootCall s (focus s)
  let uLabels := markedLabels u v huv tip hInj away T
  have hU : U = Finset.univ.image uLabels := (markedLabels_image u v huv tip hInj away T).symm
  have hSeed : seed ⊆ g.toFinset := by
    intro e he
    obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
    simp only [tipSpokes,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact hBook (true,i)
    · exact hBook (false,i)
  let owner := fun e => if e = watchedEdge u v tip r then l else rr
  have hOwnerL (e : Edge) (he : e ∈ (physicalCall l).focus) :
      e ∈ seed ∧ owner e = l := by
    have hh : (physicalCall l).focus = {watchedEdge u v tip r} :=
      watchedCall_focus u v tip r (hBook r)
    rw [hh] at he
    obtain rfl := Finset.mem_singleton.mp he
    exact ⟨watched_mem_seed u v tip T r (by simp [T]),by simp [owner]⟩
  have hOwnerR (e : Edge) (he : e ∈ (physicalCall rr).focus) :
      e ∈ seed ∧ owner e = rr := by
    have hh : (physicalCall rr).focus = {watchedEdge u v tip s} :=
      watchedCall_focus u v tip s (hBook s)
    rw [hh] at he
    obtain rfl := Finset.mem_singleton.mp he
    exact ⟨watched_mem_seed u v tip T s (by simp [T]),by
      simp [owner,(watched_distinct u v huv tip hInj away r s hNe).symm]⟩
  obtain ⟨i₁,hi₁⟩ := indexed_first r s
  obtain ⟨i₂,hi₂⟩ := indexed_second r s
  have hL : l = rootCall (indexedRoots r s i₁) (focus (indexedRoots r s i₁)) := by rw [hi₁]
  have hR : rr = rootCall (indexedRoots r s i₂) (focus (indexedRoots r s i₂)) := by rw [hi₂]
  have hCover := actual_pair_cover hinit (indexedRoots r s) focus physical (fun _ => by simp [focus,realRootFocus,physical,physicalFocus])
    i₁ i₂ l rr hL hR (watchedCall_regular u v tip r (hBook r))
      (watchedCall_regular u v tip s (hBook s)) hNe fuel hCap t get hUnit seed U hSeed
      (marked_canonical u v tip away T) (marked_edges_known u v tip T)
      (marked_seed_triangle_free u v tip away T) owner hOwnerL hOwnerR d uLabels hU hVert hBad
  simp only [hi₁,hi₂] at hCover
  exact hCover

/-- All bad ideal book tapes are covered by the finite family of
one/two-tip witnesses. When the conflict was within one root's tape,
its companion already belongs to the same marked tip. -/
theorem full_book_covers (u v : Nat) (huv : u ≠ v) (tip : J → Nat)
    (hInj : Function.Injective tip) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (hBook : ∀ r, watchedEdge u v tip r ∈ g.toFinset)
    (hinit : ∀ T ∈ os, Eligible g T)
    (fuel d n : ℕ) (hCap : fuel ≤ L+1) (t : ℝ)
    (get : ∀ i : Owner (Tags J) os, TapeAt (g:=g) (L:=L) i)
    (hUnit : get ∈ LongBin.unitTapes)
    (hVert : ∀ T ∈ os, ∀ x ∈ faceVerts T, x < n)
    (hFail : ¬NoConflict (fun o : Address (Tags J) g os L => o.2.1)
      ((book (fun o => Catalog.catalog (nextCall o)) fuel
        (rootInput allTags (realRootFocus u v tip hBook) t)).run (flatten firstBlock get)).1) :
    ∃ r s : Tags J, r ≠ s ∧ get ∈
      markedPairEvent u v huv tip hInj away hBook r s fuel d n hCap t := by
  obtain ⟨r,s,hNe,hBad⟩ := choose_distinct_readouts _ fuel t (flatten firstBlock get) hFail
  exact ⟨r,s,hNe,marked_pair_covers u v huv tip hInj away hBook hinit r s hNe
    fuel d n hCap t get hUnit hVert hBad⟩

end
end JSP960.BookSingleSurvival.MarkedCover

