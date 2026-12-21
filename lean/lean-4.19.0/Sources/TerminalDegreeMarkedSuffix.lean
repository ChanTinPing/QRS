module

public import TerminalDegreeActualParentChart
@[expose] public section

/-! The long old-label calculation uses only the last fixed number of
ancestral births. Its fixed boundary is just the endpoints of the
current focus (at most four), not the whole earlier explored graph. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookSingleSurvival
open Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors
noncomputable section
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}

def degreeFocusVertices (c : Call R g os L) : Finset ℕ :=
  (physicalCall c).focus.biUnion (fun e=>{e.1,e.2})

theorem degree_focus_vertices_inside (c : Call R g os L) :
    focusInside c (degreeFocusVertices c) := by
  intro e he
  exact ⟨mem_biUnion.mpr ⟨e,he,by simp⟩,mem_biUnion.mpr ⟨e,he,by simp⟩⟩

theorem degree_focus_vertices_at_most_four (c : Call R g os L)
    (hR : Regular (physicalCall c)) :
    (degreeFocusVertices c).card≤4 := by
  have hf : (physicalCall c).focus.card≤2 := by
    rcases hR with ⟨_,h⟩|⟨_,_,_,h⟩ <;> omega
  unfold degreeFocusVertices
  calc
    _≤∑ e∈(physicalCall c).focus,({e.1,e.2}:Finset ℕ).card := card_biUnion_le
    _≤∑ _e∈(physicalCall c).focus,2 := sum_le_sum (fun _ _=>
      (card_insert_le _ _).trans (by simp))
    _=2*(physicalCall c).focus.card := by simp [mul_comm]
    _≤4 := by omega

theorem degree_fresh_small_boundary {S T : Finset ℕ} (hST : S⊆T)
    (xs : List ℕ) (hx : degreeFreshAlong T xs) :
    degreeFreshAlong S xs := by
  induction xs generalizing S T with
  | nil => trivial
  | cons z zs ih =>
    exact ⟨fun h=>hx.1 (hST h),ih (insert_subset_insert _ hST) hx.2⟩

theorem degree_fresh_append_suffix (S : Finset ℕ) (pre suffix : List ℕ)
    (h : degreeFreshAlong S (pre++suffix)) :
    degreeFreshAlong (S∪pre.toFinset) suffix := by
  classical
  induction pre generalizing S with
  | nil => simpa using h
  | cons z pre ih =>
    have hh := ih (insert z S) h.2
    have he : (insert z S)∪pre.toFinset=S∪(z::pre).toFinset := by
      ext j
      simp only [mem_union,mem_insert,List.toFinset_cons]
      tauto
    rwa [he] at hh

theorem degree_ancestry_append (c : Call R g os L) (a b : List (OfferType os)) :
    ancestryAddresses c (a++b)=ancestryAddresses c a++ancestryAddresses (follow c a) b := by
  induction a generalizing c with
  | nil => rfl
  | cons e es ih => simp [ancestryAddresses,follow,ih]

/-- Identify the exact clock and residual fuel at the boundary of a
retained path suffix; none are reset at the cut. -/
theorem degree_ancestry_suffix_legal (get : Address R g os L→ℝ)
    (c : Call R g os L) (fuel : ℕ) (t : ℝ) (a b : List (OfferType os))
    (h : pathConditions get fuel c t (a++b)) :
    ∃ u : ℝ,pathConditions get (fuel-a.length) (follow c a) u b := by
  induction a generalizing c fuel t with
  | nil => exact ⟨t,by simpa using h⟩
  | cons e es ih =>
    cases fuel with
    | zero => exact h.elim
    | succ k =>
      obtain ⟨u,hu⟩:=ih (nextCall (c,e)) k (get (c,e)) h.2
      exact ⟨u,by simpa [follow,List.length_cons,Nat.succ_sub_succ_eq_sub] using hu⟩

#print axioms degree_focus_vertices_at_most_four
#print axioms degree_ancestry_suffix_legal
end
end JSP960.TerminalDegreeAdaptive
