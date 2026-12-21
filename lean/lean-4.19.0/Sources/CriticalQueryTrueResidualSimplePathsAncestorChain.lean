module

public import CriticalQueryTrueResidualSimplePathsFirstExtraEarly
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition
open scoped Classical List
noncomputable section
universe u
variable {Root : Type u} {g : Graph} {os : List Offer} {L : ℕ}

theorem path_actual_ancestor_face_chain
    (hi : ∀ T∈os,Eligible g T) (c : Call Root g os L)
    (get : Address Root g os L→ℝ) (fuel : ℕ) (t : ℝ) (p : List (OfferType os))
    (hP : pathConditions get fuel c t p) (hR : Regular (physicalCall c))
    (born : Address Root g os L→ℕ) (hBorn : ∀ o∈ancestryAddresses c p,BornOver o (born o)) :
    List.Chain' (fun a b=>born a∈faceVerts b.2.1) (ancestryAddresses c p) := by
  induction p generalizing c fuel t with
  | nil => simp [ancestryAddresses,List.Chain']
  | cons u p ih =>
    cases fuel with
    | zero => exact hP.elim
    | succ j =>
      cases p with
      | nil => simp [ancestryAddresses,List.Chain']
      | cons v vs =>
        let a : Address Root g os L := (c,u)
        let b : Address Root g os L := (nextCall a,v)
        have ha : a∈catalog c := hP.1.1
        have hA := hBorn a List.mem_cons_self
        have hB := hBorn b (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨x,y,he,hFace⟩:=hB
        have hN := degree_next_focus_contains_birth hi ha hR hA (edge x y) he
        have hNext : born a∈faceVerts b.2.1 := by
          rw [hFace]
          rcases le_total x y with h|h
          · rw [edge_of_le h] at hN
            rcases hN with rfl|rfl <;> simp
          · rw [edge_comm x y,edge_of_le h] at hN
            rcases hN with rfl|rfl <;> simp
        exact .cons hNext (ih (nextCall a) j (get a) hP.2 (next_regular hi hR ha)
          (fun a ha=>hBorn a (List.mem_cons_of_mem _ ha)))

open Relation

theorem path_reverse_chain_old_from_last {V : Type*} (r : V→V→Prop)
    (l : List V) (hChain : List.Chain' r l) (last : V) (hLast : l.getLast?=some last) :
    ∀ x∈l,ReflTransGen (fun a b=>r b a) last x := by
  induction l with
  | nil => simp at hLast
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton,Option.some.injEq] at hLast
      intro y hy
      have hy' := List.mem_singleton.mp hy
      subst last
      subst y
      exact .refl
    | cons y ys =>
      have hPair : r x y ∧ List.Chain' r (y::ys) := by simpa using (List.chain'_cons'.mp hChain)
      have hLast' : (y::ys).getLast?=some last := by simpa [List.getLast?_cons] using hLast
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact (ih hPair.2 hLast' _ List.mem_cons_self).tail hPair.1
      · exact ih hPair.2 hLast' _ hv

end
end JSP960.TerminalDegreeAdaptive.ManySpines

