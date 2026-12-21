module

public import TrueFourCycleActualJobClock
public import TrueFourCycleTaggedMixedBirths
@[expose] public section

/-! True within-job order for adjacent selected physical birth marks.
The two support certificates refer to the same job; an ancestry link
between different jobs is not assigned a fictitious time inequality. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section

variable {m : ℕ} {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

def registeredDuringJob (P : Presentation O C g os) (L : BirthLog m)
    (seen : Finset ℕ) (block : List (Action C O)) (e : Edge) : Prop :=
  ∃ V ∈ firstIntroductions seen (timelineVisits P block),
    ∃ i b, e = bornResource L i b ∧ V.third = L.label i ∧ V.pivot = L.parent i

theorem registeredDuringJob_novel_focus
    (P : Presentation O C g os) (L : BirthLog m)
    (seen : Finset ℕ) (block : List (Action C O)) (e : Edge)
    (h : registeredDuringJob P L seen block e) :
    e.1 ∉ seen ∨ e.2 ∉ seen := by
  obtain ⟨v,hv,i,b,rfl,hLab,_⟩ := h
  obtain ⟨early,_,_,_,_,_,hNew⟩ := firstIntro_actual_birth P hv
  have hN : L.label i ∉ seen := by
    intro hh
    exact hNew (advance_extends P seen early (hLab.symm ▸ hh))
  have hE : L.label i ∈ edgeEnds (bornResource L i b) := by
    simp [bornResource]
  rcases Finset.mem_insert.mp hE with h | h
  · exact Or.inl (h ▸ hN)
  · exact Or.inr ((Finset.mem_singleton.mp h) ▸ hN)

theorem actual_repair_chain_adjacent_marks_in_one_job
    (P : Presentation O C g os) (prio : Offer → V) (rootTime : V) (fuel : ℕ) (root : C)
    (hRoot : (P.data root).parent = none)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {prevActs tail full : List (Action C O)} {roots : Set C}
    (hCh : Chronology P seen full) (hCa : Causal P.next (roots,∅) full)
    (hsplit : full = prevActs ++ (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1 ++ tail)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (e f : Edge) (A B : Offer) :
    let L := hCh.birthLog P hHost hCanon hSeed
    let block := (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1
    (L.asResourceForest.chainForest (L.repairMarks offers)).step e f →
    L.ownsType e A → L.ownsType f B →
    registeredDuringJob P L (advance P seen prevActs) block e →
    registeredDuringJob P L (advance P seen prevActs) block f →
    prio B < prio A := by
  dsimp only
  let L := hCh.birthLog P hHost hCanon hSeed
  let block := (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1
  intro hStep hA hB hRegE hRegF
  have hDep := (L.asResourceForest.chainUp_iff _ _ _).mp hStep.2.2
  have heNot : e ∉ L.repairMarks offers := by
    intro hm
    apply hDep.2
    simp only [ResourceForest.cutpoints,Finset.mem_union]
    exact Or.inl (Or.inl hm)
  obtain ⟨v,hv,i,b,hF,hLab,hPar⟩ := hRegF
  have hPvt : pivotResource L i = e := by
    have hPa := hDep.1
    change L.resourceParent f = some e at hPa
    rw [hF] at hPa
    exact Option.some.inj ((L.resourceParent_birth i b).symm.trans hPa)
  obtain ⟨u,w,c,o,hBlock,hV,_⟩ := firstIntro_actual_birth P hv
  change block = u ++ Action.invoke c o :: w at hBlock
  have hAt : full = (prevActs++u)++Action.invoke c o::(w++tail) := by
    rw [hsplit]
    change prevActs ++ block ++ tail = _
    rw [hBlock]
    simp only [List.append_assoc,List.cons_append]
  have hLim : (prevActs++u).length < prevActs.length + block.length := by
    rw [hBlock,List.length_append,List.length_append,List.length_cons]
    omega
  have hCall := (hAt ▸ hCh : Chronology P seen
    ((prevActs++u)++Action.invoke c o::(w++tail))).at_invoke P
  have hVSp := visit_spec P hCall.1
  have hVPar : (visit P c o).pivot = L.parent i := (congrArg PivotVisit.pivot hV.symm).trans hPar
  have hVLab : (visit P c o).third = L.label i := (congrArg PivotVisit.third hV.symm).trans hLab
  have heFocus : e ∈ (P.data c).focus := by
    have hC := hCanon _ (List.mem_toFinset.mpr (P.focusInHost _ _ hVSp.2))
    change (visit P c o).pivot false < (visit P c o).pivot true at hC
    rw [← hPvt,pivotResource,← hVPar,edge_of_le hC.le]
    exact hVSp.2
  have hOwn : L.ownsType f (P.kind o) := by
    refine ⟨i,b,hF,?_⟩
    rw [← hVSp.1,(visit P c o).verts,hVLab,hVPar]
    rfl
  have hEq := L.ownsType_unique hOwn hB
  have hNovel := registeredDuringJob_novel_focus P L _ block e hRegE
  have hIneq := actual_job_unmarked_focus_birth_clock P prio rootTime fuel root hRoot hHost
    hCh hCa hsplit hCanon hSeed hEnabled hRoots offers hOffer e hNovel hAt hLim heFocus heNot A hA
  rwa [hEq] at hIneq

end
end JSP960.TrueFourCycle

