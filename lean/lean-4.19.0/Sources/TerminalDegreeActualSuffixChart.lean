module

public import TerminalDegreeActualRouteCount
@[expose] public section

/-! Every retained **actual** suffix of a clean visited path has a
small rooted chart with the true predecessor constraint and no repeated
physical labels. The earlier time/fuel and role history are not reset. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookSingleSurvival
open Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors RareCover
noncomputable section
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}

theorem degree_follow_boundaries
    (c : Call R g os L) (a : List (OfferType os)) (U : Finset ℕ)
    (hU : focusInside c U) (born : Address R g os L→ℕ)
    (hZ : ∀ o∈ancestryAddresses c a,BornOver o (born o)) :
    focusInside (follow c a) (U∪((ancestryAddresses c a).map born).toFinset) := by
  classical
  induction a generalizing c U with
  | nil => simpa [follow,ancestryAddresses] using hU
  | cons b bs ih =>
    let o : Address R g os L := (c,b)
    have hz := hZ o List.mem_cons_self
    have hc : focusInside (nextCall o) (insert (born o) U) :=
      child_focus_inside (bornOver_inside hz (fun e he=>
        ⟨mem_insert_of_mem (hU e he).1,mem_insert_of_mem (hU e he).2⟩) (mem_insert_self ..))
    have hh := ih (nextCall o) (insert (born o) U) hc (fun p hp=>hZ p (List.mem_cons_of_mem _ hp))
    have he : (insert (born o) U)∪((ancestryAddresses (nextCall o) bs).map born).toFinset =
      U∪((ancestryAddresses c (b::bs)).map born).toFinset := by
      ext j
      simp [ancestryAddresses,o,or_comm,or_left_comm]
    rw [he] at hh
    exact hh

theorem degree_regular_along_conditioned_path
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os L) (a : List (OfferType os))
    (fuel : ℕ) (t : ℝ) (get : Address R g os L→ℝ)
    (hReg : Regular (physicalCall c)) (hC : pathConditions get fuel c t a) :
    Regular (physicalCall (follow c a)) := by
  induction a generalizing c fuel t with
  | nil => exact hReg
  | cons T as ih =>
    cases fuel with
    | zero => exact hC.elim
    | succ m =>
      exact ih (nextCall (c,T)) m (get (c,T)) (next_regular hi hReg hC.1.1) hC.2

theorem degree_actual_marked_suffix_chart
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os L) (a b : List (OfferType os))
    (fuel : ℕ) (t : ℝ) (get : Address R g os L→ℝ)
    (hReg : Regular (physicalCall c)) (hC : pathConditions get fuel c t (a++b))
    (U : Finset ℕ) (hU : focusInside c U) (born : Address R g os L→ℕ)
    (hZ : ∀ o∈ancestryAddresses c (a++b),BornOver o (born o))
    (hFresh : degreeFreshAlong U ((ancestryAddresses c (a++b)).map born)) :
    let f := follow c a
    let H := degreeFocusVertices f
    H.card≤4 ∧ ∃ es,
      degreeParentChart g H none ((ancestryAddresses f b).map born) es (b.map Subtype.val) := by
  classical
  dsimp only
  let f := follow c a
  let H := degreeFocusVertices f
  have hA := pathConditions_prefix get c fuel t a b hC
  have hReg' := degree_regular_along_conditioned_path hi c a fuel t get hReg hA
  have hSides : ancestryAddresses c (a++b)=ancestryAddresses c a++ancestryAddresses f b :=
    degree_ancestry_append c a b
  rw [hSides] at hZ hFresh
  have hB := degree_follow_boundaries c a U hU born (fun o ho=>hZ o (List.mem_append_left _ ho))
  have hSub : H⊆(U∪((ancestryAddresses c a).map born).toFinset) := by
    intro w hw
    obtain ⟨e,he,hw⟩:=mem_biUnion.mp hw
    have hh := hB e he
    rcases mem_insert.mp hw with rfl|hw
    · exact hh.1
    · exact (mem_singleton.mp hw).symm ▸ hh.2
  rw [List.map_append] at hFresh
  have hF := degree_fresh_append_suffix U _ _ hFresh
  have hF' := degree_fresh_small_boundary hSub _ hF
  obtain ⟨cut,hcut⟩:=degree_ancestry_suffix_legal get c fuel t a b hC
  exact ⟨degree_focus_vertices_at_most_four f hReg',
    degree_actual_ancestry_parent_chart hi f get (fuel-a.length) cut b hcut hReg' H none
      (degree_focus_vertices_inside f) (by simp) born
      (fun o ho=>hZ o (List.mem_append_right _ ho)) hF'⟩

#print axioms degree_actual_marked_suffix_chart
end
end JSP960.TerminalDegreeAdaptive
