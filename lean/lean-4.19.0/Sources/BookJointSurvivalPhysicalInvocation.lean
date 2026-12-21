module

public import BookJointSurvivalInvocationProgram
@[expose] public section

/-! Physical focus geometry for the instrumented chronological evaluator. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

def seenAfter (seen : Finset ℕ) (vs : List PivotVisit) : Finset ℕ :=
  seen ∪ (vs.map PivotVisit.third).toFinset

theorem seenAfter_extends (seen : Finset ℕ) (vs : List PivotVisit) :
    seen ⊆ seenAfter seen vs := Finset.subset_union_left

@[simp] theorem seenAfter_nil (seen : Finset ℕ) : seenAfter seen [] = seen := by simp [seenAfter]
@[simp] theorem seenAfter_cons (seen : Finset ℕ) (v : PivotVisit) (vs : List PivotVisit) :
    seenAfter seen (v::vs) = seenAfter (insert v.third seen) vs := by
  ext x
  simp [seenAfter]

@[simp] theorem seenAfter_append (seen : Finset ℕ) (xs ys : List PivotVisit) :
    seenAfter seen (xs++ys) = seenAfter (seenAfter seen xs) ys := by
  ext x
  simp [seenAfter]

theorem VisitTrace.append {host : Finset Edge} {seen : Finset ℕ} {xs ys : List PivotVisit}
    (hx : VisitTrace host seen xs) (hy : VisitTrace host (seenAfter seen xs) ys) :
    VisitTrace host seen (xs++ys) := by
  induction hx with
  | nil => simpa using hy
  | cons hFace hPos _ ih =>
    exact .cons hFace hPos (ih (by simpa using hy))

def coversFocus (seen : Finset ℕ) (focus : Finset Edge) : Prop :=
  ∀ e ∈ focus, e.1 ∈ seen ∧ e.2 ∈ seen

theorem coversFocus.mono {seen seen' : Finset ℕ} {f : Finset Edge}
    (h : coversFocus seen f) (hs : seen ⊆ seen') : coversFocus seen' f := by
  intro e he
  exact ⟨hs (h e he).1,hs (h e he).2⟩

theorem PivotVisit.verts (v : PivotVisit) :
    faceVerts v.face = {v.third,v.pivot false,v.pivot true} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact v.third_mem
    · exact v.left_mem
    · exact v.right_mem
  · rw [faceVerts_card]
    simp [v.pivot_ne,v.third_ne]

theorem PivotVisit.covers_child (v : PivotVisit) (seen : Finset ℕ)
    (hSeen : ∀ b, v.pivot b ∈ seen) (f : Finset Edge) (hf : f ⊆ faceEdges v.face) :
    coversFocus (insert v.third seen) f := by
  intro e he
  have hV := face_edge_endpoints (hf he)
  have hsub : faceVerts v.face ⊆ insert v.third seen := by
    rw [v.verts]
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hSeen false)
    · exact Finset.mem_insert_of_mem (hSeen true)
  exact ⟨hsub hV.1,hsub hV.2⟩

private def offerVisitAB (T : Offer) : PivotVisit := {
  face := T
  pivot := fun b => if b then T.b else T.a
  third := T.c
  left_mem := by simp
  right_mem := by simp
  third_mem := by simp
  pivot_ne := by simpa using T.ab.ne
  third_ne := by intro b; cases b; exact (T.ab.trans T.bc).ne'; exact T.bc.ne'
}
private def offerVisitAC (T : Offer) : PivotVisit := {
  face := T
  pivot := fun b => if b then T.c else T.a
  third := T.b
  left_mem := by simp
  right_mem := by simp
  third_mem := by simp
  pivot_ne := by simpa using (T.ab.trans T.bc).ne
  third_ne := by intro b; cases b; exact T.ab.ne'; exact T.bc.ne
}
private def offerVisitBC (T : Offer) : PivotVisit := {
  face := T
  pivot := fun b => if b then T.c else T.b
  third := T.a
  left_mem := by simp
  right_mem := by simp
  third_mem := by simp
  pivot_ne := by simpa using T.bc.ne
  third_ne := by intro b; cases b; exact T.ab.ne; exact (T.ab.trans T.bc).ne
}

private theorem exists_visit_for_edge {T : Offer} {e : Edge} (he : e ∈ T.edges) :
    ∃ v : PivotVisit, v.face = T ∧ (v.pivot false,v.pivot true) = e := by
  simp [Offer.edges] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨offerVisitAB T,rfl,rfl⟩
  · exact ⟨offerVisitBC T,rfl,rfl⟩
  · exact ⟨offerVisitAC T,rfl,rfl⟩

namespace PhysicalInvocation
open JSP960.BookSingleSurvival.Actual InvocationProgram

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

/-- Canonically choose a pivot from a genuine catalog slot. The value off
the catalog is immaterial and is never consulted by the scanner. -/
noncomputable def visit (c : C) (o : O) : PivotVisit := by
  classical
  exact if h : ∃ v : PivotVisit, v.face = P.kind o ∧
      (v.pivot false,v.pivot true) ∈ (P.data c).focus
    then Classical.choose h else offerVisitAB (P.kind o)

theorem visit_spec {c : C} {o : O} (h : o ∈ P.catalog c) :
    (visit P c o).face = P.kind o ∧
    ((visit P c o).pivot false,(visit P c o).pivot true) ∈ (P.data c).focus := by
  classical
  obtain ⟨e,hf,hT⟩ := (P.sound c o h).2.2
  obtain ⟨v,hV,hE⟩ := exists_visit_for_edge hT
  have hEx : ∃ v : PivotVisit, v.face = P.kind o ∧
      (v.pivot false,v.pivot true) ∈ (P.data c).focus := ⟨v,hV,hE ▸ hf⟩
  rw [visit,dite_eq_left hEx]
  exact Classical.choose_spec hEx

private theorem visit_pivot_seen {c : C} {o : O} {seen : Finset ℕ}
    (ho : o ∈ P.catalog c) (hSeen : coversFocus seen (P.data c).focus) :
    ∀ b, (visit P c o).pivot b ∈ seen := by
  have h := hSeen _ (visit_spec P ho).2
  intro b
  cases b
  · exact h.1
  · exact h.2

private theorem visit_host {c : C} {o : O}
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (ho : o ∈ P.catalog c) : faceEdges (visit P c o).face ⊆ g.toFinset := by
  rw [(visit_spec P ho).1]
  exact hHost _ (P.sound c o ho).1

private theorem visit_child_covered {c : C} {o : O} {seen : Finset ℕ}
    (ho : o ∈ P.catalog c) (hSeen : coversFocus seen (P.data c).focus) :
    coversFocus (insert (visit P c o).third seen) (P.data (P.next o)).focus := by
  apply PivotVisit.covers_child _ _ (visit_pivot_seen P ho hSeen) _
  rw [P.childFocus c o ho,(visit_spec P ho).1]
  exact Finset.sdiff_subset

theorem batch_legal (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (c : C) (t : V) (ls : List (O × V))
    (hc : ∀ p ∈ ls, p.1 ∈ P.catalog c)
    (runChild : O → V → List (C × O) × Bool)
    (hr : ∀ o ∈ P.catalog c, ∀ v seen, coversFocus seen (P.data (P.next o)).focus →
      VisitTrace g.toFinset seen ((runChild o v).1.map (fun p => visit P p.1 p.2)))
    (seen : Finset ℕ) (hSeen : coversFocus seen (P.data c).focus) :
    VisitTrace g.toFinset seen ((runBatch runChild c t ls).1.map (fun p => visit P p.1 p.2)) := by
  induction ls generalizing seen with
  | nil => exact .nil _
  | cons p ls ih =>
    rcases p with ⟨o,v⟩
    have ho := hc (o,v) (by simp)
    have hTail := fun p hp => hc p (List.mem_cons_of_mem _ hp)
    by_cases ht : v < t
    · have hP := visit_pivot_seen P ho hSeen
      have hC := hr o ho v (insert (visit P c o).third seen) (visit_child_covered P ho hSeen)
      have hF := visit_host P hHost ho
      cases hB : (runChild o v).2
      · simp only [runBatch,ht,ite_true,hB,ite_false,Bool.false_eq_true,List.map_cons,List.map_append]
        apply VisitTrace.cons hF hP
        apply hC.append
        apply ih hTail
        exact hSeen.mono ((Finset.subset_insert _ _).trans (seenAfter_extends _ _))
      · simp only [runBatch,ht,ite_true,hB,List.map_cons]
        exact .cons hF hP hC
    · simp only [runBatch,ht,ite_false]
      exact ih hTail seen hSeen

theorem run_legal (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset) (get : O → V)
    (fuel : ℕ) (c : C) (t : V) (seen : Finset ℕ)
    (hSeen : coversFocus seen (P.data c).focus) :
    VisitTrace g.toFinset seen
      ((run get P.catalog P.next fuel c t).1.map (fun p => visit P p.1 p.2)) := by
  induction fuel generalizing c t seen with
  | zero => exact .nil _
  | succ k ih =>
    rw [run]
    apply batch_legal P hHost c t _ (fun _ hp => fst_mem_of_ordered hp)
    · intro o _ v s hs
      exact ih (P.next o) v s hs
    · exact hSeen

theorem runBook_legal (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset) (get : O → V)
    (fuel : ℕ) (t : V) (cs : List C) (seen : Finset ℕ)
    (hRoots : ∀ c ∈ cs, coversFocus seen (P.data c).focus) :
    VisitTrace g.toFinset seen
      ((runBook get P.catalog P.next fuel t cs).1.map (fun p => visit P p.1 p.2)) := by
  induction cs generalizing seen with
  | nil => exact .nil _
  | cons c cs ih =>
    have hFirst := run_legal P hHost get fuel c t seen (hRoots c (by simp))
    cases hRes : (run get P.catalog P.next fuel c t).2
    · simpa only [runBook,hRes,Bool.false_eq_true,ite_false] using hFirst
    · simp only [runBook,hRes,ite_true,List.map_append]
      apply hFirst.append
      apply ih
      intro q hq
      exact (hRoots q (List.mem_cons_of_mem _ hq)).mono (seenAfter_extends _ _)

/-- Real priority runs have a recovered enrollment graph (the Bool
output's terminal meaning is separately verified by runBook_result and
Actual.eager_book_terminal_iff). -/
noncomputable def recoveredBookBirthLog (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (get : O → V) (fuel : ℕ) (t : V) (cs : List C) (seen : Finset ℕ)
    (hRoots : ∀ c ∈ cs, coversFocus seen (P.data c).focus)
    (seed : Finset Edge) (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hSeed : seed ⊆ within seen g.toFinset) :=
  (runBook_legal P hHost get fuel t cs seen hRoots).birthLog hCanon hSeed

end PhysicalInvocation
end JSP960.BookJointSurvival
