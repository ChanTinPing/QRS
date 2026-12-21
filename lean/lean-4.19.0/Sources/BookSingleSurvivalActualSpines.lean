module

public import BookSingleSurvivalScaffoldClosure
@[expose] public section

/-! # Actual selected spines close the finite short-defect support -/
namespace JSP960.BookSingleSurvival.ActualSpines

open TerminalInvariants RemovalProcess Catalog Visits
open BookJointSurvival Chronological RegisteredSupport SeedOrigin CanonicalDefect
open ScaffoldClosure PriorCompetition VisitUnique DefectPaths
open scoped List

universe u
noncomputable section

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _

variable (r s : Call Root g os L) (fuel : ℕ) (t u : ℝ)
variable (get : Address Root g os L → ℝ)

abbrev trace := (canonicalVisits r fuel t get).1 ++ (canonicalVisits s fuel u get).1

structure Spine where
  start : Call Root g os L
  limit : ℝ
  path : List (OfferType os)
  origin : (start = r ∧ limit = t) ∨ (start = s ∧ limit = u)
  lengthBound : path.length ≤ fuel
  conditions : pathConditions get fuel start limit path
  ordered : ancestryEntries start path <+ trace r s fuel t u get

theorem spine_exists (q : Address Root g os L) (h : .enter q ∈ trace r s fuel t u get) :
    ∃ P : Spine r s fuel t u get, (ancestryAddresses P.start P.path).getLast? = some q := by
  rcases List.mem_append.mp h with hr | hs
  · obtain ⟨p,_,hp,hf,hSub,hCond⟩ := actual_path_with_competitor_losses r fuel t get q hr
    exact ⟨⟨r,t,p,Or.inl ⟨rfl,rfl⟩,hp,hCond,hSub.trans (List.sublist_append_left _ _)⟩,hf⟩
  · obtain ⟨p,_,hp,hf,hSub,hCond⟩ := actual_path_with_competitor_losses s fuel u get q hs
    exact ⟨⟨s,u,p,Or.inr ⟨rfl,rfl⟩,hp,hCond,hSub.trans (List.sublist_append_right _ _)⟩,hf⟩

def emptySpine : Spine r s fuel t u get := by
  refine ⟨r,t,[],Or.inl ⟨rfl,rfl⟩,Nat.zero_le _,?_,List.nil_sublist _⟩
  cases fuel <;> trivial

variable {r s fuel t u get}

abbrev Spine.addresses (P : Spine r s fuel t u get) := ancestryAddresses P.start P.path

theorem Spine.mem_entry (P : Spine r s fuel t u get) {a : Address Root g os L}
    (ha : a ∈ P.addresses) : .enter a ∈ trace r s fuel t u get := by
  apply P.ordered.subset
  rw [ancestry_append_entry]
  exact List.mem_map.mpr ⟨a,ha,rfl⟩

theorem Spine.prior_read (P : Spine r s fuel t u get) {a : Address Root g os L}
    (ha : a ∈ P.addresses) : [.read a,.enter a] <+ trace r s fuel t u get := by
  rcases List.mem_append.mp (P.mem_entry ha) with hr | hs
  · exact (canonical_entry_has_prior_read r fuel t get a hr).trans (List.sublist_append_left _ _)
  · exact (canonical_entry_has_prior_read s fuel u get a hs).trans (List.sublist_append_right _ _)

theorem Spine.focus_inside (P : Spine r s fuel t u get) {U : Finset Nat}
    (hr : focusInside r U) (hs : focusInside s U) : focusInside P.start U :=
  P.origin.elim (fun h => h.1.symm ▸ hr) (fun h => h.1.symm ▸ hs)

theorem last_mem {T : Type*} {p : List T} {a : T} (h : p.getLast? = some a) : a ∈ p := by
  obtain ⟨b,hb⟩ := List.getLast?_eq_some_iff.mp h
  simp [hb]

theorem spine_of_old_label
    (hinit : ∀ T ∈ os, Eligible g T)
    (pre post : List (Event (Op Root g os L))) (q : Op Root g os L)
    (hSplit : trace r s fuel t u get = pre.map erase ++ .enter q.1 :: post.map erase)
    (hN : (trace r s fuel t u get).Nodup)
    (G : ExtraAt (spec hinit (fun a => a = r ∨ a = s)) pre.reverse q) :
    ∃ P : Spine r s fuel t u get,
      (∀ a ∈ P.addresses, .enter a ∈ pre.map erase) ∧
      (G.before.state.data.rank G.y = 0 ∨ ∃ a ∈ P.addresses, G.y ∈ faceVerts a.2.1) := by
  by_cases h0 : G.before.state.data.rank G.y = 0
  · exact ⟨emptySpine r s fuel t u get,by simp [emptySpine,Spine.addresses,ancestryAddresses],Or.inl h0⟩
  · let D := G.before.owners.birth G.y (Nat.pos_of_ne_zero h0)
    have hEnter : .enter D.occ ∈ pre :=
      List.mem_reverse.mp ((entered_mem _ _).mp D.occPast)
    have hMem : .enter D.occ.1 ∈ pre.map erase := List.mem_map.mpr ⟨_,hEnter,rfl⟩
    obtain ⟨P,hP⟩ := spine_exists r s fuel t u get D.occ.1 (by rw [hSplit]; exact List.mem_append_left _ hMem)
    refine ⟨P,?_,Or.inr ⟨D.occ.1,last_mem hP,?_⟩⟩
    · obtain ⟨early,rest,hB⟩ := List.append_of_mem hMem
      have hTran : trace r s fuel t u get =
          early ++ .enter D.occ.1 :: (rest ++ .enter q.1 :: post.map erase) := by
        rw [hSplit,hB,List.append_assoc]
        rfl
      intro v hv
      by_cases h : v = D.occ.1
      · exact h.symm ▸ hMem
      · rw [hB]
        exact List.mem_append_left _ (selected_ancestors_before_last P.start P.path
          early _ D.occ.1 (hTran ▸ hN) (hTran ▸ P.ordered) hP v hv h)
    · change G.y ∈ faceVerts ((spec hinit (fun a => a = r ∨ a = s)).kind D.occ)
      rw [D.vertices]
      simp

/-- Two actual canonical replays suffice, including when the second
spine is empty or both spines originate in the same root. Both paths
keep the true earlier-candidate failures, not only decreasing clocks. -/
theorem actual_closed_spines
    (hinit : ∀ T ∈ os, Eligible g T)
    (pre post : List (Event (Op Root g os L))) (q : Op Root g os L)
    (hSplit : trace r s fuel t u get = pre.map erase ++ .enter q.1 :: post.map erase)
    (hN : (trace r s fuel t u get).Nodup)
    (G : ExtraAt (spec hinit (fun a => a = r ∨ a = s)) pre.reverse q)
    (seed : Finset Edge) (U : Finset Nat) (hOrigin : Origin seed U G.before.state)
    (hSeed : ∀ e ∈ seed, e.1 ∈ U ∧ e.2 ∈ U)
    (hr : focusInside r U) (hs : focusInside s U) :
    ∃ (P Q : Spine r s fuel t u get),
      (P.addresses.getLast? = some q.1) ∧
      let j := (P.addresses ++ Q.addresses).toFinset.card
      ∃ (V : Finset Nat) (E : Finset Edge),
        V.card ≤ U.card+j ∧ seed ⊆ E ∧ E ⊆ g.toFinset ∧
          E.card = seed.card+2*j+1 ∧ ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V := by
  have hEntry : .enter q.1 ∈ trace r s fuel t u get := by simp [hSplit]
  obtain ⟨P,hP⟩ := spine_exists r s fuel t u get q.1 hEntry
  obtain ⟨Q,hQ,hY⟩ := spine_of_old_label hinit pre post q hSplit hN G
  refine ⟨P,Q,hP,?_⟩
  apply closed_actual_scaffold hinit _ _ hN pre post hSplit G seed U hOrigin hSeed
    P.start Q.start P.path Q.path (P.focus_inside hr hs) (Q.focus_inside hr hs)
  · intro a ha hne
    rcases List.mem_append.mp ha with hh | hh
    · exact selected_ancestors_before_last P.start P.path _ _ _
        (hSplit ▸ hN) (hSplit ▸ P.ordered) hP a hh hne
    · exact hQ a hh
  · exact List.mem_append_left _ (last_mem hP)
  · intro a ha
    exact (List.mem_append.mp ha).elim (fun h => P.prior_read h) (fun h => Q.prior_read h)
  · rcases hY with hY | ⟨a,ha,hVal⟩
    · exact Or.inl hY
    · exact Or.inr ⟨a,List.mem_append_right _ ha,hVal⟩

end
end JSP960.BookSingleSurvival.ActualSpines

