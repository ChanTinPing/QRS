module

public import TerminalDegreeLateBoundaryTrim
@[expose] public section

/-! All physical tests in an actual late path are on its new births
and the at most four endpoints of its own untouched start focus.
This works for any equivalent recipe of its faces and birth labels. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors PathLayout
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}

theorem degree_late_face_roster
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os L)
    (get : Address R g os L→ℝ) (fuel : ℕ) (t : ℝ)
    (a b : List (OfferType os)) (hP : pathConditions get fuel c t (a++b))
    (hReg : Regular (physicalCall c)) (U : Finset ℕ) (hU : focusInside c U)
    (born : Address R g os L→ℕ)
    (hZ : ∀ o∈ancestryAddresses c (a++b),BornOver o (born o))
    (hF : degreeFreshAlong U ((ancestryAddresses c (a++b)).map born))
    (ts : List (ℕ×ℕ×ℕ))
    (hT : ts.map Prod.fst=(ancestryAddresses c (a++b)).map born)
    (hW : (a++b).map (faceVerts ∘ Subtype.val)=ts.map (fun w=>{w.1,w.2.1,w.2.2})) :
    let A := degreeFocusVertices (follow c a)
    let zs := (ts.drop a.length).map Prod.fst
    A.card≤4 ∧ ∀ v∈ts.drop a.length,
      ({v.1,v.2.1,v.2.2}:Finset ℕ)⊆A∪zs.toFinset := by
  classical
  dsimp only
  let A := degreeFocusVertices (follow c a)
  let labs := (ancestryAddresses (follow c a) b).map born
  have hMap : (ts.drop a.length).map Prod.fst=labs := by
    rw [List.map_drop,hT,degree_ancestry_append,List.map_append]
    have hLen : ((ancestryAddresses c a).map born).length=a.length := by simp [ancestry_length]
    rw [←hLen,List.drop_left]
  have hFaces : (ts.drop a.length).map (fun w=>{w.1,w.2.1,w.2.2})=
      b.map (faceVerts ∘ Subtype.val) := by
    rw [List.map_drop,←hW,List.map_append]
    have hLen : (a.map (faceVerts ∘ Subtype.val)).length=a.length := by simp
    rw [←hLen,List.drop_left]
  obtain ⟨hA,es,hChart⟩:=degree_actual_marked_suffix_chart hi c a b fuel t get hReg hP U hU born hZ hF
  obtain ⟨vs,_,hL,hB,hSupp⟩:=degree_parent_chart_triples g A none labs es (b.map Subtype.val) hChart
  refine ⟨hA,?_⟩
  intro v hv x hx
  rw [hMap]
  have hV : ({v.1,v.2.1,v.2.2}:Finset ℕ)∈vs.map (fun w=>{w.1,w.2.1,w.2.2}) := by
    rw [←hB,List.map_map,←hFaces]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  obtain ⟨w,hw,he⟩:=List.mem_map.mp hV
  rw [←he] at hx
  rcases mem_insert.mp hx with rfl|hx
  · exact mem_union_right _ (List.mem_toFinset.mpr (hL ▸ List.mem_map.mpr ⟨w,hw,rfl⟩))
  · rcases mem_insert.mp hx with rfl|hx
    · exact (hSupp w hw).1
    · exact (mem_singleton.mp hx).symm ▸ (hSupp w hw).2.1

#print axioms degree_late_face_roster
end
end JSP960.TerminalDegreeAdaptive
