module

public import BookJointSurvivalExtraMarkedGeometry
@[expose] public section

/-! Enlarging the marked ancestry changes neither the real chronological
prefix nor the deterministic raw-depth cutoff. The extracted earlier
assays and clock-order comparisons remain exact. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog PhysicalInvocation
open scoped List

theorem outsideCanonical_enlarge {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) {m : ℕ} (L : BirthLog m)
    (S T : Finset Edge) (h : S ⊆ T) (c : C) (hOld : outsideCanonical P L S c) :
    outsideCanonical P L T c := by
  intro e he hOrd hSeed hOutside
  exact hOld e he hOrd hSeed (fun hs => hOutside (h hs))

section Canonical
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
set_option maxHeartbeats 1400000 in
theorem canonical_native_common_evidence_extra_marks
    (hinit : ∀ T ∈ os, Eligible g T)
    (prio : Offer → ℝ) (D : ℕ) (t : ℝ)
    (cs : List (Call Root g os B)) (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ cs, coversFocus seen (physicalCall c).focus)
    (hRootSeed : ∀ c ∈ cs, (physicalCall c).focus ⊆ seed)
    (hDistinct : (cs.map Call.root).Nodup)
    (hDepth : ∀ c ∈ cs, D + c.history.back.length ≤ B+1)
    (hNo : ∀ c ∈ cs, ¬ RawReach (fun o => prio o.2.val) catalog nextCall D c t)
    {xs zs : List (Action (Call Root g os B) (Address Root g os B))}
    (hPref : (timedBook (fun o => prio o.2.val) catalog nextCall D t cs).1 = xs++zs)
    (offers : Finset Offer) (hO : ∀ T ∈ os, T ∈ offers) (extraMarks : Finset Edge) :
    let P₀ := actualPresentation Root g os B hinit
    let get : Address Root g os B → ℝ := prio ∘ P₀.kind
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let H := ((hPref ▸ timedBook_safe P₀ get D t cs seen hRoots : Chronology P₀ seen (xs++zs)).prefix P₀)
    let V := H.birthLog P₀ hHost hCanon hSeed
    let M := V.repairMarks offers ∪ extraMarks
    let F := V.asResourceForest.chainForest M
    ∀ (i j : Fin (firstIntroductions seen (timelineVisits P₀ xs)).length) (b d : Bool),
      F.step (V.bornEdge j d) (V.bornEdge i b) → j ∉ V.retainedTwins M →
      ∃ (A : Offer) (root : Call Root g os B),
        A = actualBirthType hinit seen xs i ∧
        (physicalCall root).parent = some (actualBirthType hinit seen xs j) ∧
        (timed get catalog nextCall D root (prio A)).2 = true ∧
        (∀ c o, Action.invoke c o ∈ (timed get catalog nextCall D root (prio A)).1 →
          P₀.kind o ∉ V.retainedBirthTypes M (actualBirthType hinit seen xs)) ∧
        ∃ ev : AssayEvidence P₀ V offers M xs,
          ev.block.Sublist xs ∧ ev.root = root ∧ ev.block = (timed get catalog nextCall D root (prio A)).1 ∧
          ev.port.focus = {V.bornEdge j false,V.bornEdge j true} := by
  intro P₀ get hHost H V M F i j b d hStep hT
  let hc := (hPref ▸ timedBook_causal get catalog nextCall D t cs ({c | c ∈ cs},∅)
    (fun _ h => h) : Causal P₀.next ({c | c ∈ cs},∅) (xs++zs)).prefix
  obtain ⟨u,v,c,o,hx,hLab,hFresh,hFocus,T₀,hParent,hBirth⟩ :=
    H.native_pair_at_chain_link_extra_marks P₀ hHost hc hCanon hSeed hEnabled hRootSeed offers hO extraMarks i j b d hStep hT
  have hActual := H.actual_fresh_owner_type P₀ hHost hx hCanon hSeed i hFresh hLab b
  have hm : Action.invoke c o ∈ xs := hx.symm ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨early,gap,late,hPass,hEq⟩ := timedBook_stopped_common_fuel_preceding get catalog nextCall D t cs
    hNo (timed_canonical_book_nodup get D t cs hDistinct hDepth) ⟨zs,hPref.symm⟩ hm
  have hOld := H.block_context P₀ hHost hc hEq hCanon hSeed hEnabled hRootSeed offers hO
  have hSub : V.repairMarks offers ⊆ M := Finset.subset_union_left
  have hCor := V.asResourceForest.retain_mono_marks hSub
  let block := (timed get catalog nextCall D c (get o)).1
  have hCon : block ⊆ xs ∧ Chronology P₀ (advance P₀ seen early) block ∧
      (∀ z a, Action.invoke z a ∈ block → P₀.kind a ∈ offers ∧ V.asEnrollment.admitted (P₀.kind a)) ∧
      (∀ z a, Action.invoke z a ∈ block → outsideCanonical P₀ V (V.asResourceForest.retain M) z) ∧
      (∀ z a, Action.read z a ∈ block → outsideCanonical P₀ V (V.asResourceForest.retain M) z) :=
    ⟨hOld.1,hOld.2.1,hOld.2.2.1,
    fun z a ha => outsideCanonical_enlarge P₀ V _ _ hCor z (hOld.2.2.2.1 z a ha),
    fun z a ha => outsideCanonical_enlarge P₀ V _ _ hCor z (hOld.2.2.2.2 z a ha)⟩
  let ev := AssayEvidence.native_pair_marked P₀ V offers M hSub hFocus hParent hBirth hStep hT hActual prio D
    hCon (canonical_catalog_type_injective hinit)
  have hFwd := native_pair_timed_forward_marked P₀ V offers M hSub hFocus hParent hBirth hStep hT hActual prio D
    hCon.2.1 hCon.2.2.1 hCon.2.2.2.1
  have hTy := canonical_actual_birth_verts hinit hHost H hCanon hSeed
  have hTyI : V.ownsType (V.bornEdge i b) (actualBirthType hinit seen xs i) := ⟨i,b,rfl,hTy i⟩
  have hParent' : T₀ = actualBirthType hinit seen xs j := offer_eq_of_verts_eq (hBirth.trans (hTy j).symm)
  refine ⟨P₀.kind o,c,V.ownsType_unique hActual hTyI,hParent' ▸ hParent,hPass,?_ ,ev,?_ ,rfl,rfl,rfl⟩
  · exact repair_assay_does_not_invoke_retained_types P₀ V M _ hTy hFwd.2.2
  · change (timed get catalog nextCall D c (get o)).1 <+ xs
    rw [hEq]
    exact ((List.prefix_append _ _).sublist).trans ((List.suffix_append _ _).sublist)

end Canonical

section Generic
variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)
theorem Chronology.actual_repair_chain_clock_step_extra_marks
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full : List (Action C O)} {roots : Set C}
    (h : Chronology P seen full) (hc : Causal P.next (roots,∅) full)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers) (extraMarks : Finset Edge)
    (prio : Offer → V) (rootTime : V)
    (hClock : ∀ c o, Action.invoke c o ∈ full → prio (P.kind o) < actualCut P prio rootTime c) :
    let L := h.birthLog P hHost hCanon hSeed
    let T := L.asResourceForest.chainForest (L.repairMarks offers ∪ extraMarks)
    ∀ e f A B, T.step e f → L.ownsType e A → L.ownsType f B → prio B < prio A := by
  classical
  intro L T e f A B hStep he hf
  have hDep := (L.asResourceForest.chainUp_iff _ _ _).mp hStep.2.2
  have heNot : e ∉ L.repairMarks offers := by
    intro hm
    apply hDep.2
    simp only [ResourceForest.cutpoints,Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hm))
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

end Generic

theorem canonical_decoded_clock_order_extra_marks {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T) (prio : Offer → ℝ)
    (D : ℕ) (t : ℝ) (cs : List (Call Root g os B)) (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ cs, coversFocus seen (physicalCall c).focus)
    (hRootSeed : ∀ c ∈ cs, (physicalCall c).focus ⊆ seed)
    (hRootParent : ∀ c ∈ cs, (physicalCall c).parent = none)
    {xs zs : List (Action (Call Root g os B) (Address Root g os B))}
    (hPref : (timedBook (fun o => prio o.2.val) catalog nextCall D t cs).1 = xs++zs)
    (offers : Finset Offer) (hO : ∀ T ∈ os, T ∈ offers) (extraMarks : Finset Edge) :
    let P₀ := actualPresentation Root g os B hinit
    let get : Address Root g os B → ℝ := prio ∘ P₀.kind
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let H := ((hPref ▸ timedBook_safe P₀ get D t cs seen hRoots : Chronology P₀ seen (xs++zs)).prefix P₀)
    let V := H.birthLog P₀ hHost hCanon hSeed
    let M := V.repairMarks offers ∪ extraMarks
    ∀ (F : LabelledPlane (Edge ⊕ Fin (firstIntroductions seen (timelineVisits P₀ xs)).length)),
      (∀ x p, (x,p) ∈ F.entries none ↔
        x ∈ (V.bipartiteRetention M).nodes ∧ V.bipartiteParent x = p) →
      (F.mapNodes V.visibleShapeNode).shapeClockOrder M prio := by
  intro P₀ get hHost H V M F hF
  have hTy := canonical_actual_birth_verts hinit hHost H hCanon hSeed
  have hOrient := canonical_birthLog_ordered hinit hHost H hCanon hSeed
  apply (V.shapeClockOrder_iff M F hF hOrient (actualBirthType hinit seen xs) hTy prio).mpr
  have hc := (hPref ▸ timedBook_causal get catalog nextCall D t cs ({c | c ∈ cs},∅)
    (fun _ h => h) : Causal P₀.next ({c | c ∈ cs},∅) (xs++zs)).prefix
  have hCl := timedBook_invocation_cut P₀ prio t D cs hRootParent
  intro e f h
  exact H.actual_repair_chain_clock_step_extra_marks P₀ hHost hc hCanon hSeed hEnabled hRootSeed offers hO extraMarks prio t
    (fun c o ho => hCl c o (hPref.symm ▸ List.mem_append_left _ ho)) e f _ _ h
    (V.resourceType_owned_on_chain M _ hTy h.1)
    (V.resourceType_owned_on_chain M _ hTy h.2.1)


end JSP960.BookJointSurvival.Timeline
