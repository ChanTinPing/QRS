module

public import BookJointSurvivalDecodedPlan
@[expose] public section

/-! On the actual scanner, pivot endpoints are in canonical order.
Decoded pair starts and their cutoff types can therefore be recovered
without an extra orientation table for the discarded chronological scan. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

theorem BirthLog.decoded_pair_cut_iff {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention marks).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true) (i j : Fin m) :
    (F.mapNodes L.visibleShapeNode).visiblePairCut marks (L.label j,L.pivot j) (L.label i,L.pivot i) ↔
      j ∉ L.retainedTwins marks ∧ ∃ b d : Bool,
        (L.asResourceForest.chainForest marks).step (L.bornEdge j d) (L.bornEdge i b) := by
  classical
  let T := L.asResourceForest
  let R := T.retain marks
  constructor
  · rintro ⟨_,_,d,hS,b,hC⟩
    rw [L.canonical_spoke_recovery j (!d) (hOrient j),L.visibleResources_eq marks F hT] at hS
    rw [L.canonical_spoke_recovery j d (hOrient j),L.canonical_spoke_recovery i b (hOrient i),
      L.visibleChainLink_iff marks F hT] at hC
    refine ⟨?_,b,d,hC⟩
    intro hj
    have hh := (Finset.mem_filter.mp hj).2
    cases d
    · exact hS hh.2
    · exact hS hh.1
  · rintro ⟨hTwin,b,d,hC⟩
    have hJR := (T.mem_chainNodes_iff marks _).mp hC.1
    have hIR := (T.mem_chainNodes_iff marks _).mp hC.2.1
    have hJ : j ∈ L.retainedBirths marks :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,hJR.1⟩
    have hI : i ∈ L.retainedBirths marks :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hIR.1⟩
    refine ⟨(L.visibleBirthList_mem marks F hT _).mpr ⟨j,hJ,rfl⟩,
      (L.visibleBirthList_mem marks F hT _).mpr ⟨i,hI,rfl⟩,d,?_ ,b,?_⟩
    · rw [L.canonical_spoke_recovery j (!d) (hOrient j),L.visibleResources_eq marks F hT]
      intro hS
      apply hTwin
      have hV := hJR.1
      cases d
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hV,hS⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS,hV⟩
    · rw [L.canonical_spoke_recovery j d (hOrient j),L.canonical_spoke_recovery i b (hOrient i),
        L.visibleChainLink_iff marks F hT]
      exact hC

namespace Timeline
open PhysicalInvocation
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog

theorem canonical_birthLog_ordered {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (hInit : ∀ t ∈ os, Eligible g t)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action (Call Root g os B) (Address Root g os B))}
    (h : Chronology (actualPresentation Root g os B hInit) seen xs)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset) :
    ∀ i, (h.birthLog _ hHost hCanon hSeed).parent i false ≤
      (h.birthLog _ hHost hCanon hSeed).parent i true := by
  intro i
  let P := actualPresentation Root g os B hInit
  let v := (firstIntroductions seen (timelineVisits P xs)).get i
  change v.pivot false ≤ v.pivot true
  obtain ⟨u,w,c,o,hx,hv,_⟩ := firstIntro_actual_birth P
    (show v ∈ firstIntroductions seen (timelineVisits P xs) from List.get_mem _ _)
  have hCat := (hx ▸ h : Chronology P seen (u++Action.invoke c o::w)).at_invoke P
  have hpivot := (visit_spec P hCat.1).2
  change ((visit P c o).pivot false,(visit P c o).pivot true) ∈ physicalFocus c.focus at hpivot
  obtain ⟨e,_,he⟩ := Finset.mem_map.mp hpivot
  have he' : e.val = ((visit P c o).pivot false,(visit P c o).pivot true) := he
  have hOrd := hCanon e.val e.property
  rw [he',← hv] at hOrd
  exact hOrd.le

end Timeline
end JSP960.BookJointSurvival
