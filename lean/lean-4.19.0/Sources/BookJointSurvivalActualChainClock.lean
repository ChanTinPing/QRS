module

public import BookJointSurvivalDistinctChainClocks
@[expose] public section

/-! Feed actual shared priorities into the cut physical birth forest.
Every chain link is strictly decreasing at its distinct physical type;
the branch-clock losses are the separately counted retained twins. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual PhysicalInvocation

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

theorem Chronology.actual_repair_chain_clock_step
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full : List (Action C O)} {roots : Set C}
    (h : Chronology P seen full) (hc : Causal P.next (roots,∅) full)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (prio : Offer → V) (rootTime : V)
    (hClock : ∀ c o, Action.invoke c o ∈ full → prio (P.kind o) < actualCut P prio rootTime c) :
    let L := h.birthLog P hHost hCanon hSeed
    let T := L.asResourceForest.chainForest (L.repairMarks offers)
    ∀ e f A B, T.step e f → L.ownsType e A → L.ownsType f B → prio B < prio A := by
  classical
  intro L T e f A B hStep he hf
  have hDep := (L.asResourceForest.chainUp_iff _ _ _).mp hStep.2.2
  have heNot : e ∉ L.repairMarks offers := by
    intro hm
    apply hDep.2
    simp only [ResourceForest.cutpoints,Finset.mem_union]
    exact Or.inl (Or.inl hm)
  obtain ⟨i,b,hE,hFace⟩ := hf
  have hePivot : edge (L.parent i false) (L.parent i true) = e := by
    have hPa := hDep.1
    change L.resourceParent f = some e at hPa
    rw [hE] at hPa
    exact Option.some.inj ((L.resourceParent_birth i b).symm.trans hPa)
  let v := (firstIntroductions seen (timelineVisits P full)).get i
  have hv : v ∈ firstIntroductions seen (timelineVisits P full) := List.get_mem _ _
  obtain ⟨u,w,c,o,hs,hV,_⟩ := firstIntro_actual_birth P hv
  have hCall := (hs ▸ h : Chronology P seen (u++Action.invoke c o::w)).at_invoke P
  have hVSp := visit_spec P hCall.1
  have hCoord : (visit P c o).pivot = L.parent i := congrArg PivotVisit.pivot hV.symm
  have hLabel : (visit P c o).third = L.label i := congrArg PivotVisit.third hV.symm
  have heFocus : e ∈ (P.data c).focus := by
    have hCanon' := hCanon _ (List.mem_toFinset.mpr (P.focusInHost _ _ hVSp.2))
    change (visit P c o).pivot false < (visit P c o).pivot true at hCanon'
    rw [← hePivot,← hCoord,edge_of_le hCanon'.le]
    exact hVSp.2
  have hB : P.kind o = B := by
    apply offer_eq_of_verts_eq
    rw [← hVSp.1,(visit P c o).verts,hLabel,hCoord,hFace]
    rfl
  have ha := h.invocation_below_unmarked_birth P hHost hc hCanon hSeed hEnabled hRoots
    offers hOffer prio rootTime hClock u w c o hs e heFocus heNot A he
  rwa [hB] at ha

end JSP960.BookJointSurvival.Timeline
