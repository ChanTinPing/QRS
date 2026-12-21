module

public import BookSingleSurvivalCanonicalDefect
@[expose] public section

/-!
# The charged defect carries actual decreasing ancestry chains

A raw eager read is not asserted to have a selected priority. An actual
birth entry, including the final defective birth, has its own priority
strictly below its actual parent cutoff and appears at the end of a
genuine descending chain.
-/
namespace JSP960.BookSingleSurvival.DefectPaths

open TerminalInvariants RemovalProcess Catalog Eager Visits TapeSupport
open BirthLedger OwnerLedger Chronological CanonicalDefect
open JSP960.BookJointSurvival
open scoped List
universe u v
noncomputable section

variable {Root : Type u} {V : Type v} [LinearOrder V]
variable {g : Graph} {os : List Offer} {L : Nat}

abbrev Addr := Address Root g os L

/-- A nonempty list of actual entered occurrences ending at the target
entry; no claim is made about the time of a merely eager read. -/
structure EnteredPath (c : Call Root g os L) (t : V)
    (get : Addr (Root:=Root) (g:=g) (os:=os) (L:=L) → V) (tr : List (Event (Address Root g os L)))
    (o : Address Root g os L) where
  path : List (OfferType os)
  nonempty : path ≠ []
  decreases : Visits.decreases get c t path
  final : (ancestryAddresses c path).getLast? = some o
  sublist : ancestryEntries c path <+ tr

theorem ancestry_append_entry (c : Call Root g os L) (p : List (OfferType os)) :
    ancestryEntries c p = (ancestryAddresses c p).map Event.enter := by
  induction p generalizing c with
  | nil => rfl
  | cons T p ih => simp [ancestryEntries, ancestryAddresses, ih]

theorem EnteredPath.strict (c : Call Root g os L) (t : V)
    (get : Address Root g os L → V) (tr : List (Event (Address Root g os L)))
    (o : Address Root g os L) (P : EnteredPath c t get tr o) :
    (ancestryAddresses c P.path).Pairwise (fun a b => get b < get a) :=
  decreases_pairwise get c t P.path P.decreases

theorem path_to_actual_entry (c : Call Root g os L) (fuel : Nat) (t : V)
    (get : Address Root g os L → V) (o : Address Root g os L)
    (he : .enter o ∈ (canonicalVisits c fuel t get).1) :
    ∃ P : EnteredPath c t get (canonicalVisits c fuel t get).1 o, P.path.length ≤ fuel := by
  induction fuel generalizing c t with
  | zero => simp [canonicalVisits,scannerVisits] at he
  | succ j ih =>
    let ord := ((catalog c).map (fun p => (p, get p))).mergeSort fun x y => decide (x.2 ≤ y.2)
    let recCall := fun p v => canonicalVisits (nextCall p) j v get
    have hp : .enter o ∈ (orderedVisits recCall t ord).1 := by
      change .enter o ∈ (catalog c).map Event.read ++ (orderedVisits recCall t ord).1 at he
      rcases List.mem_append.mp he with hh | hh
      · obtain ⟨a,_,heq⟩ := List.mem_map.mp hh
        cases heq
      · exact hh
    obtain ⟨p,hpM,hLt,ho⟩ := orderedVisits_event_origin recCall t ord (.enter o) hp
    have hperm : ord.Perm ((catalog c).map (fun p => (p,get p))) :=
      List.mergeSort_perm _ _
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hpM)
    obtain ⟨owner,T⟩ := a
    have hx : owner = c := (catalog_mem.mp ha).1
    subst owner
    rcases ho with ho | ⟨ho,hsub⟩
    · have hEq : o = (c,T) := Event.enter.inj ho
      subst o
      exact ⟨⟨[T],by simp,⟨hLt,True.intro⟩,rfl,List.singleton_sublist.mpr he⟩,
        by simp⟩
    · obtain ⟨P,hP⟩ := ih (nextCall (c,T)) (get (c,T)) ho
      let Q : EnteredPath c t get (canonicalVisits c (j+1) t get).1 o := {
        path := T :: P.path
        nonempty := by simp
        decreases := ⟨hLt,P.decreases⟩
        final := by
          have hh : ancestryAddresses (nextCall (c,T)) P.path ≠ [] := by
            cases hPth : P.path with
            | nil => exact (P.nonempty hPth).elim
            | cons x xs => simp [ancestryAddresses]
          change ((c,T) :: ancestryAddresses (nextCall (c,T)) P.path).getLast? = some o
          cases hAddr : ancestryAddresses (nextCall (c,T)) P.path with
          | nil => exact (hh hAddr).elim
          | cons x xs =>
            have hf := P.final
            rw [hAddr] at hf
            exact hf
        sublist := ((P.sublist.cons_cons _).trans hsub).trans (List.sublist_append_right _ _)
      }
      exact ⟨Q, by change P.path.length + 1 ≤ j + 1; omega⟩

def atReadout (c d : Call Root g os L) (fuel : Nat) (t u : V)
    (get : Address Root g os L → V) (o : Address Root g os L) : Prop :=
  (∃ P : EnteredPath c t get (canonicalVisits c fuel t get).1 o, P.path.length ≤ fuel) ∨
  (∃ P : EnteredPath d u get (canonicalVisits d fuel u get).1 o, P.path.length ≤ fuel)

/-- The defective birth lies on one actual root chain. Its old other
endpoint is either a still-rank-zero label or was itself born on another
actual chain entirely sourced in the preceding recorded event list.
The choice of chain for each entry is from one of the *two selected*
root replays only. -/
theorem two_paths_at_defect (hinit : ∀ T ∈ os, Eligible g T)
    (c d : Call Root g os L) (fuel : Nat) (t u : V)
    (get : Address Root g os L → V)
    (pre post : List (Event (Op Root g os L))) (o : Op Root g os L)
    (hSplit : (canonicalVisits c fuel t get).1 ++ (canonicalVisits d fuel u get).1 =
      pre.map erase ++ .enter o.1 :: post.map erase)
    (G : ExtraAt (spec hinit (fun x => x = c ∨ x = d)) pre.reverse o) :
    atReadout c d fuel t u get o.1 ∧
      (G.before.state.data.rank G.y = 0 ∨
        ∃ p : Op Root g os L, .enter p ∈ pre ∧ atReadout c d fuel t u get p.1 ∧
          faceVerts ((spec hinit (fun x => x = c ∨ x = d)).kind p) =
            insert G.y (G.before.state.data.parents G.y)) := by
  have hw (p : Address Root g os L)
      (hp : .enter p ∈ (canonicalVisits c fuel t get).1 ++ (canonicalVisits d fuel u get).1) :
      atReadout c d fuel t u get p := by
    rcases List.mem_append.mp hp with hh | hh
    · exact Or.inl (path_to_actual_entry c fuel t get p hh)
    · exact Or.inr (path_to_actual_entry d fuel u get p hh)
  refine ⟨hw o.1 (by simp [hSplit]),?_⟩
  by_cases hzero : G.before.state.data.rank G.y = 0
  · exact Or.inl hzero
  · have hPos : 0 < G.before.state.data.rank G.y := Nat.pos_of_ne_zero hzero
    let born := G.before.owners.birth G.y hPos
    have hPre : .enter born.occ ∈ pre := List.mem_reverse.mp ((entered_mem _ _).mp born.occPast)
    have hMap : .enter born.occ.1 ∈ pre.map erase := List.mem_map.mpr ⟨.enter born.occ,hPre,rfl⟩
    have hAct : .enter born.occ.1 ∈ (canonicalVisits c fuel t get).1 ++ (canonicalVisits d fuel u get).1 := by
      rw [hSplit]
      exact List.mem_append_left _ hMap
    refine Or.inr ⟨born.occ,hPre,hw born.occ.1 hAct,?_⟩
    rw [born.vertices,born.parents]
    ext x
    simp
    tauto

end
end JSP960.BookSingleSurvival.DefectPaths
