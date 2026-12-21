module

public import TerminalDegreeRealLateFaceRoster
@[expose] public section

/-! Count the external labels of a late fork from the two actual
fully specified old prefixes. Their focussed edges are already
fixed for every continuation. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors PathLayout
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}

theorem degree_ancestry_take (c : Call R g os L) (p : List (OfferType os)) (n : ℕ) :
    ancestryAddresses c (p.take n)=(ancestryAddresses c p).take n := by
  induction n generalizing c p with
  | zero => rfl
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons x xs => simp [ancestryAddresses,ih]

theorem degree_late_face_roster_for_drop
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os L)
    (get : Address R g os L→ℝ) (fuel : ℕ) (t : ℝ)
    (p : List (OfferType os)) (hP : pathConditions get fuel c t p)
    (hReg : Regular (physicalCall c)) (U : Finset ℕ) (hU : focusInside c U)
    (born : Address R g os L→ℕ)
    (hZ : ∀ o∈ancestryAddresses c p,BornOver o (born o))
    (hF : degreeFreshAlong U ((ancestryAddresses c p).map born))
    (ts : List (ℕ×ℕ×ℕ))
    (hT : ts.map Prod.fst=(ancestryAddresses c p).map born)
    (hW : p.map (faceVerts ∘ Subtype.val)=ts.map (fun w=>{w.1,w.2.1,w.2.2}))
    (n : ℕ) :
    let A := degreeFocusVertices (follow c (p.take n))
    let zs := (ts.drop n).map Prod.fst
    A.card≤4 ∧ ∀ v∈ts.drop n,({v.1,v.2.1,v.2.2}:Finset ℕ)⊆A∪zs.toFinset := by
  classical
  let a := p.take n
  let b := p.drop n
  have hAB : a++b=p := List.take_append_drop _ _
  have hlen : ts.length=p.length := by
    have hh := congrArg List.length hW
    simpa only [List.length_map] using hh.symm
  have hDrop : ts.drop a.length=ts.drop n := by
    simp only [a,List.length_take,←hlen]
    by_cases hn : n≤ts.length
    · rw [min_eq_left hn]
    · have hn' : ts.length≤n := by omega
      rw [min_eq_right hn',List.drop_eq_nil_iff.mpr hn',List.drop_eq_nil_iff.mpr (le_refl _)]
  have hh := degree_late_face_roster hi c get fuel t a b (hAB.symm ▸ hP) hReg U hU born
    (hAB.symm ▸ hZ) (hAB.symm ▸ hF) ts (hAB.symm ▸ hT) (hAB.symm ▸ hW)
  dsimp only at hh ⊢
  rwa [hDrop] at hh

theorem degree_focus_vertices_live_bounded
    (c : Call R g os L) (n : ℕ)
    (hE : ∀ e∈g.toFinset,e.1<n ∧ e.2<n) :
    ∀ v∈degreeFocusVertices c,v<n := by
  classical
  intro v hv
  obtain ⟨e,he,hm⟩:=mem_biUnion.mp hv
  change e∈physicalFocus c.focus at he
  obtain ⟨E,hE',rfl⟩:=mem_map.mp he
  have hh := hE E.val E.2
  rcases mem_insert.mp hm with he|he
  · exact he.symm ▸ hh.1
  · exact (mem_singleton.mp he).symm ▸ hh.2

#print axioms degree_late_face_roster_for_drop
end
end JSP960.TerminalDegreeAdaptive
