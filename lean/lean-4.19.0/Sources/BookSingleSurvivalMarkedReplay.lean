module

public import BookSingleSurvivalDefectPaths
@[expose] public section

/-!
# Instantiate the actual stopped ledger on the reduced marked book

A repeat concerns one or two watched roots. Retain both anchor spokes
of those roots' tips, not all spokes of the original growing book.
No edge of the prefix host is erased: extra edges between marked
labels are exactly the initial defects.
-/
namespace JSP960.BookSingleSurvival.MarkedReplay
open TerminalInvariants RemovalProcess Catalog Eager Visits
open SeedAndAncestors CanonicalDefect
open JSP960.BookJointSurvival
noncomputable section
universe u v

variable {J : Type u} {V : Type v} [LinearOrder V]
variable {g : Graph} {os : List Offer} {L : Nat}

def markedVerts (u v : Nat) (tip : J → Nat) (marks : Finset J) : Finset Nat :=
  insert u (insert v (marks.image tip))

def watchedEdge (u v : Nat) (tip : J → Nat) (r : Bool × J) : Edge :=
  edge (if r.1 then u else v) (tip r.2)

theorem watched_distinct (u v : Nat) (huv : u ≠ v) (tip : J → Nat)
    (hinj : Function.Injective tip) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (r s : Bool × J) (hne : r ≠ s) :
    watchedEdge u v tip r ≠ watchedEdge u v tip s := by
  intro hh
  rcases r with ⟨rb,ri⟩
  rcases s with ⟨sb,si⟩
  have ht : tip ri = tip si := by
    rcases edge_eq_iff.mp hh with h | h
    · exact h.2
    · cases rb
      · exact ((away si).2 h.1.symm).elim
      · exact ((away si).1 h.1.symm).elim
  have hri : ri = si := hinj ht
  subst si
  rcases edge_eq_iff.mp hh with h | h
  · have hAnchor : (if rb then u else v) = (if sb then u else v) := h.1
    cases rb <;> cases sb <;> first
      | exact hne rfl
      | exact huv (by simpa using hAnchor.symm)
      | exact huv (by simpa using hAnchor)
  · have hBad : (if rb then u else v) = tip ri := h.1
    cases rb
    · exact (away ri).2 (by simpa using hBad.symm)
    · exact (away ri).1 (by simpa using hBad.symm)

theorem marked_canonical (u v : Nat) (tip : J → Nat)
    (away : ∀ i, tip i ≠ u ∧ tip i ≠ v) (marks : Finset J) :
    ∀ e ∈ markedSeed u v tip marks, e.1 < e.2 := by
  intro e he
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
  simp [tipSpokes] at hi
  have hh (x y : Nat) (h : x ≠ y) : (edge x y).1 < (edge x y).2 := by
    rcases lt_or_gt_of_ne h with hl | hl
    · simpa [edge_of_le hl.le] using hl
    · simpa [edge_comm x y,edge_of_le hl.le] using hl
  rcases hi with rfl | rfl
  · exact hh _ _ (away i).1.symm
  · exact hh _ _ (away i).2.symm

theorem marked_edges_known (u v : Nat) (tip : J → Nat) (marks : Finset J) :
    ∀ e ∈ markedSeed u v tip marks,
      e.1 ∈ markedVerts u v tip marks ∧ e.2 ∈ markedVerts u v tip marks := by
  intro e he
  obtain ⟨i,hi,hh⟩ := Finset.mem_biUnion.mp he
  have hk : tip i ∈ markedVerts u v tip marks := by
    unfold markedVerts
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
  have hpair (x y : Nat) (hx : x ∈ markedVerts u v tip marks)
      (hy : y ∈ markedVerts u v tip marks) :
      (edge x y).1 ∈ markedVerts u v tip marks ∧ (edge x y).2 ∈ markedVerts u v tip marks := by
    rcases le_total x y with hl | hl
    · simpa only [edge_of_le hl] using And.intro hx hy
    · simpa only [edge_comm x y,edge_of_le hl] using And.intro hy hx
  simp [tipSpokes] at hh
  rcases hh with rfl | rfl
  · exact hpair _ _ (by simp [markedVerts]) hk
  · exact hpair _ _ (by simp [markedVerts]) hk

theorem watched_mem_seed (u v : Nat) (tip : J → Nat) (marks : Finset J)
    (r : Bool × J) (h : r.2 ∈ marks) : watchedEdge u v tip r ∈ markedSeed u v tip marks := by
  apply Finset.mem_biUnion.mpr
  refine ⟨r.2,h,?_⟩
  rcases r with ⟨b,i⟩
  cases b <;> simp [watchedEdge,tipSpokes]

theorem marked_seed_triangle_free (u v : Nat) (tip : J → Nat)
    (away : ∀ i, tip i ≠ u ∧ tip i ≠ v) (marks : Finset J) :
    ∀ T : Offer, ¬faceEdges T ⊆ markedSeed u v tip marks := by
  intro T h
  let Anchor (x : Nat) := x = u ∨ x = v
  have hsum {x y : Nat} (hxy : edge x y ∈ markedSeed u v tip marks) :
      (Anchor x ∧ ¬Anchor y) ∨ (Anchor y ∧ ¬Anchor x) := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hxy
    have hAway : ¬ Anchor (tip i) := by
      simp [Anchor,(away i).1,(away i).2]
    simp only [tipSpokes,Finset.mem_insert,Finset.mem_singleton,edge_eq_iff] at hi
    rcases hi with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact Or.inl ⟨Or.inl rfl,hAway⟩
    · exact Or.inr ⟨Or.inl rfl,hAway⟩
    · exact Or.inl ⟨Or.inr rfl,hAway⟩
    · exact Or.inr ⟨Or.inr rfl,hAway⟩
  have ha : T.a ∈ faceVerts T := by simp
  have hb : T.b ∈ faceVerts T := by simp
  have hc : T.c ∈ faceVerts T := by simp
  have h₁ := hsum (h (edge_mem_faceEdges_iff.mpr ⟨ha,hb,T.ab.ne⟩))
  have h₂ := hsum (h (edge_mem_faceEdges_iff.mpr ⟨ha,hc,(T.ab.trans T.bc).ne⟩))
  have h₃ := hsum (h (edge_mem_faceEdges_iff.mpr ⟨hb,hc,T.bc.ne⟩))
  tauto

def watchedCall (u v : Nat) (tip : J → Nat) (r : Bool × J)
    (h : watchedEdge u v tip r ∈ g.toFinset) : Call (Bool × J) g os L :=
  rootCall r {⟨watchedEdge u v tip r,h⟩}

theorem watchedCall_focus (u v : Nat) (tip : J → Nat) (r : Bool × J)
    (h : watchedEdge u v tip r ∈ g.toFinset) :
    (physicalCall (watchedCall (L:=L) (os:=os) u v tip r h)).focus = {watchedEdge u v tip r} := by
  simp [physicalCall,physicalFocus,watchedCall,rootCall]

theorem watchedCall_regular (u v : Nat) (tip : J → Nat) (r : Bool × J)
    (h : watchedEdge u v tip r ∈ g.toFinset) :
    Regular (physicalCall (watchedCall (L:=L) (os:=os) u v tip r h)) := by
  refine Or.inl ⟨rfl,?_⟩
  rw [watchedCall_focus,Finset.card_singleton]

variable [DecidableEq J]

theorem pair_marked_actual_outcome
    (u v : Nat) (huv : u ≠ v) (tip : J → Nat) (hinj : Function.Injective tip)
    (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (r s : Bool × J) (hne : r ≠ s)
    (hSeed : markedSeed u v tip {r.2,s.2} ⊆ g.toFinset)
    (hinit : ∀ T ∈ os, Eligible g T)
    (fuel : Nat) (hCap : fuel ≤ L + 1) (t z : V) (get : Address (Bool × J) g os L → V) :
    let c := watchedCall u v tip r (hSeed (watched_mem_seed u v tip _ r (by simp)))
    let d := watchedCall u v tip s (hSeed (watched_mem_seed u v tip _ s (by simp)))
    Outcome hinit (fun x => x = c ∨ x = d)
      ((canonicalVisits c fuel t get).1 ++ (canonicalVisits d fuel z get).1)
      (markedSeed u v tip {r.2,s.2}) (markedVerts u v tip {r.2,s.2}) := by
  intro c d
  let owner := fun e => if e = watchedEdge u v tip r then c else d
  have hC : ∀ e ∈ (physicalCall c).focus,
      e ∈ markedSeed u v tip {r.2,s.2} ∧ owner e = c := by
    intro e he
    rw [watchedCall_focus] at he
    obtain rfl := Finset.mem_singleton.mp he
    exact ⟨watched_mem_seed u v tip _ r (by simp),by simp [owner]⟩
  have hD : ∀ e ∈ (physicalCall d).focus,
      e ∈ markedSeed u v tip {r.2,s.2} ∧ owner e = d := by
    intro e he
    rw [watchedCall_focus] at he
    obtain rfl := Finset.mem_singleton.mp he
    exact ⟨watched_mem_seed u v tip _ s (by simp),
      by simp [owner,(watched_distinct u v huv tip hinj away r s hne).symm]⟩
  exact pair_actual_first_defect hinit c d (watchedCall_regular _ _ _ _ _) (watchedCall_regular _ _ _ _ _)
    fuel t z get hCap hCap hne _ _ (marked_canonical u v tip away _)
    (marked_edges_known u v tip _) hSeed (marked_seed_triangle_free u v tip away _) owner hC hD

omit [DecidableEq J] in
theorem single_marked_actual_outcome
    (u v : Nat) (tip : J → Nat) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (r : Bool × J) (hSeed : markedSeed u v tip {r.2} ⊆ g.toFinset)
    (hinit : ∀ T ∈ os, Eligible g T)
    (fuel : Nat) (hCap : fuel ≤ L + 1) (t : V) (get : Address (Bool × J) g os L → V) :
    let c := watchedCall u v tip r (hSeed (watched_mem_seed u v tip _ r (by simp)))
    Outcome hinit (· = c) (canonicalVisits c fuel t get).1 (markedSeed u v tip {r.2})
      (markedVerts u v tip {r.2}) := by
  intro c
  let owner : Edge → Call (Bool × J) g os L := fun _ => c
  have hC : ∀ e ∈ (physicalCall c).focus, e ∈ markedSeed u v tip {r.2} ∧ owner e = c := by
    intro e he
    rw [watchedCall_focus] at he
    obtain rfl := Finset.mem_singleton.mp he
    exact ⟨watched_mem_seed u v tip _ r (by simp),rfl⟩
  exact single_actual_first_defect hinit c (watchedCall_regular _ _ _ _ _) fuel t get hCap _ _
    (marked_canonical u v tip away _) (marked_edges_known u v tip _) hSeed
    (marked_seed_triangle_free u v tip away _) owner hC

end
end JSP960.BookSingleSurvival.MarkedReplay
