module

public import CriticalQueryTrueResidualSimplePathsLayoutChart
public import CriticalQueryTrueResidualSimplePathsFociCount
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset BookJointSurvival RemovalProcess TerminalInvariants
open scoped Classical
noncomputable section

def p3WordVertices : List Offer→Finset ℕ
  | [] => ∅
  | x::xs => faceVerts x∪p3WordVertices xs

theorem p3_word_vertices_card (xs : List Offer) :
    (p3WordVertices xs).card≤3*xs.length := by
  induction xs with
  | nil => simp [p3WordVertices]
  | cons x xs ih =>
    have h := card_union_le (faceVerts x) (p3WordVertices xs)
    simp only [p3WordVertices,List.length_cons]
    rw [faceVerts_card] at h
    omega

theorem p3_mem_word_vertices (xs : List Offer) (y : ℕ) :
    y∈p3WordVertices xs ↔ ∃ T∈xs,y∈faceVerts T := by
  induction xs with
  | nil => simp [p3WordVertices]
  | cons x xs ih =>
    simp only [p3WordVertices,mem_union,ih,List.mem_cons]
    constructor
    · rintro (he|⟨T,hT,hY⟩)
      · exact ⟨x,Or.inl rfl,he⟩
      · exact ⟨T,Or.inr hT,hY⟩
    · rintro ⟨T,hT,hY⟩
      rcases hT with rfl|h
      · exact Or.inl hY
      · exact Or.inr ⟨T,h,hY⟩

theorem p3_old_births_covered_by_early_faces (xs : List Offer) (ts : List (ℕ×ℕ×ℕ))
    (h : xs.map faceVerts=ts.map (fun w=>({w.1,w.2.1,w.2.2}:Finset ℕ))) :
    (ts.map Prod.fst).toFinset⊆p3WordVertices xs := by
  intro z hz
  obtain ⟨v,hv,he⟩:=List.mem_map.mp (List.mem_toFinset.mp hz)
  have hV : ({v.1,v.2.1,v.2.2}:Finset ℕ)∈xs.map faceVerts :=
    h.symm ▸ List.mem_map.mpr ⟨v,hv,rfl⟩
  obtain ⟨T,hT,hE⟩:=List.mem_map.mp hV
  rw [←he]
  exact (p3_mem_word_vertices xs _).mpr ⟨T,hT,hE.symm ▸ (by simp)⟩

theorem p3_old_boundary_inventory
    (U : Finset ℕ) (xs : List Offer) (ts : List (ℕ×ℕ×ℕ))
    (d z y : ℕ) (F : Finset ℕ)
    (hTape : xs.map faceVerts=ts.map (fun w=>({w.1,w.2.1,w.2.2}:Finset ℕ)))
    (hSub : p3SmallBoundary (ts.drop d) z y⊆U∪((ts.take d).map Prod.fst).toFinset)
    (hCov : p3SmallBoundary (ts.drop d) z y⊆F∪{z,y}) :
    p3SmallBoundary (ts.drop d) z y∈p3FocusBoundaryCandidates F (U∪p3WordVertices (xs.take d)) ∧
    p3SmallBoundary (ts.drop d) z y⊆U∪p3WordVertices (xs.take d) := by
  have hT := congrArg (List.take d) hTape
  simp only [←List.map_take] at hT
  have hE := p3_old_births_covered_by_early_faces _ _ hT
  have hInv : p3SmallBoundary (ts.drop d) z y⊆ U∪p3WordVertices (xs.take d) := by
    intro v hv
    exact (mem_union.mp (hSub hv)).elim (mem_union_left _) (fun hx=>mem_union_right _ (hE hx))
  exact ⟨p3_mem_focus_boundary_candidates _ _ _ z y hInv hCov,hInv⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines

