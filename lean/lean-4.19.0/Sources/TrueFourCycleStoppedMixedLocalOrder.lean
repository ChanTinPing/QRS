module

public import TrueFourCycleStoppedMixedPairReplay
public import TrueFourCycleActualJobPaidOrder
@[expose] public section

/-! Actual raw-time order for two retained marks that were first
registered inside the same source job (or a stopped prefix of that
job). Only invocations present before the cut supply this order. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

private theorem stopped_current_job_invoke_of_novel_focus
    (P : Presentation O C g os) (prio : Offer → V) (rootTime : V) (fuel : ℕ) (root : C)
    {seen : Finset ℕ} {prevActs block tail full : List (Action C O)}
    (hCh : Chronology P seen full)
    (hsplit : full = prevActs ++ block ++ tail)
    (hPrefix : block <+: (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1)
    (e : Edge) (hnovel : e.1 ∉ advance P seen prevActs ∨ e.2 ∉ advance P seen prevActs)
    {early late : List (Action C O)} {c : C} {o : O}
    (hAt : full = early ++ Action.invoke c o :: late)
    (hLim : early.length < prevActs.length + block.length)
    (he : e ∈ (P.data c).focus) :
    Action.invoke c o ∈ (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1 := by
  have hEnd : early.length < prevActs.length + block.length := hLim
  have hStart : prevActs.length ≤ early.length := by
    by_contra! h
    have hp : prevActs <+: full := ⟨block++tail,by simpa only [List.append_assoc] using hsplit.symm⟩
    have hE : early <+: full := ⟨Action.invoke c o::late,hAt.symm⟩
    have hEP : early <+: prevActs := by
      rw [List.prefix_iff_eq_take.mp hE,List.prefix_iff_eq_take.mp hp]
      exact List.take_prefix_take_left h.le
    obtain ⟨rest,hr⟩ := hEP
    have hIn : advance P seen early ⊆ advance P seen prevActs := by
      rw [← hr,advance_append]
      exact advance_extends P _ _
    have heNow := ((hAt ▸ hCh : Chronology P seen
      (early++Action.invoke c o::late)).at_invoke P).2 e he
    exact hnovel.elim (fun h₁ => h₁ (hIn heNow.1)) (fun h₂ => h₂ (hIn heNow.2))
  have hNth : full[early.length]? = some (Action.invoke c o) := by
    rw [hAt,List.getElem?_append_right le_rfl]
    simp
  rw [show full = prevActs ++ (block ++ tail) from by simpa only [List.append_assoc] using hsplit,
    List.getElem?_append_right hStart,List.getElem?_append_left (show early.length-prevActs.length < block.length by omega)] at hNth
  exact hPrefix.subset (List.mem_of_getElem? hNth)

/-- If the unmarked physical focus was not available at this job's
start, the decreasing earlier-birth comparison uses only this
job's genuine raw tape. It remains valid when other jobs precede
or follow it in the full observed geometry. -/
theorem actual_stopped_job_unmarked_focus_birth_clock
    (P : Presentation O C g os) (prio : Offer → V) (rootTime : V) (fuel : ℕ) (root : C)
    (hRoot : (P.data root).parent = none)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {prevActs block tail full : List (Action C O)} {roots : Set C}
    (hCh : Chronology P seen full) (hCa : Causal P.next (roots,∅) full)
    (hsplit : full = prevActs ++ block ++ tail)
    (hPrefix : block <+: (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (e : Edge) (hnovel : e.1 ∉ advance P seen prevActs ∨ e.2 ∉ advance P seen prevActs)
    {early late : List (Action C O)} {c : C} {o : O}
    (hAt : full = early ++ Action.invoke c o :: late)
    (hLim : early.length < prevActs.length + block.length)
    (he : e ∈ (P.data c).focus) :
    let L := hCh.birthLog P hHost hCanon hSeed
    e ∉ L.repairMarks offers →
    ∀ T, L.ownsType e T → prio (P.kind o) < prio T := by
  dsimp only
  refine invocation_below_unmarked_birth_local_job P hHost hCh hCa hCanon hSeed hEnabled hRoots
    offers hOffer prio rootTime e _ ?_ early late c o hAt hLim he
  intro early' late' c' o' hAt' hLim' he'
  have hM := stopped_current_job_invoke_of_novel_focus P prio rootTime fuel root hCh hsplit hPrefix e hnovel
    hAt' hLim' he'
  have hCut : rootTime = actualCut P prio rootTime root := by simp [actualCut,hRoot]
  exact timed_invocation_cut P prio rootTime fuel root rootTime hCut c' o' hM

theorem actual_stopped_repair_chain_adjacent_marks_in_one_job
    (P : Presentation O C g os) (prio : Offer → V) (rootTime : V) (fuel : ℕ) (root : C)
    (hRoot : (P.data root).parent = none)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {prevActs block tail full : List (Action C O)} {roots : Set C}
    (hCh : Chronology P seen full) (hCa : Causal P.next (roots,∅) full)
    (hsplit : full = prevActs ++ block ++ tail)
    (hPrefix : block <+: (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (e f : Edge) (A B : Offer) (M : Finset Edge) :
    let L := hCh.birthLog P hHost hCanon hSeed
    L.repairMarks offers ⊆ M → (L.asResourceForest.chainForest M).step e f →
    L.ownsType e A → L.ownsType f B →
    registeredDuringJob P L (advance P seen prevActs) block e →
    registeredDuringJob P L (advance P seen prevActs) block f →
    prio B < prio A := by
  dsimp only
  let L := hCh.birthLog P hHost hCanon hSeed
  intro hMarks hStep hA hB hRegE hRegF
  have hDep := (L.asResourceForest.chainUp_iff _ _ _).mp hStep.2.2
  have heNot : e ∉ L.repairMarks offers := by
    intro hm
    apply hDep.2
    simp only [ResourceForest.cutpoints,Finset.mem_union]
    exact Or.inl (Or.inl (hMarks hm))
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
  have hIneq := actual_stopped_job_unmarked_focus_birth_clock P prio rootTime fuel root hRoot hHost
    hCh hCa hsplit hPrefix hCanon hSeed hEnabled hRoots offers hOffer e hNovel hAt hLim heFocus heNot A hA
  rwa [hEq] at hIneq

end
end JSP960.TrueFourCycle
