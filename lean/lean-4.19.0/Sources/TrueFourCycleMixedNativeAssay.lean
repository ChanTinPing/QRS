module

public import TrueFourCycleActualSourcePosition
@[expose] public section

/-! An unbroken retained physical pair in the actual mixed timeline
has an authentic preceding off-core assay on its own hybrid array.
This certifies the pruned check without assuming that any enclosing
signed ledger is an all-positive book. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section

set_option maxHeartbeats 1700000 in
theorem canonical_mixed_native_pair_evidence
    {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T)
    (k : ℕ) (seen : Finset ℕ) (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (roots : Set (Call Root g os B)) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hSeen : ∀ J ∈ Js, coversFocus seen (physicalCall J.root).focus)
    (prio : MixedJob (Address Root g os B) (Call Root g os B) ℝ → Offer → ℝ)
    (hPrio : ∀ J ∈ Js, J.get = fun o => prio J o.2.val)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ roots, (physicalCall c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (hCap : ∀ J ∈ Js, ¬ rawOfferWalkWithin offers (prio J) k)
    (extraMarks : Finset Edge) :
    let P := actualPresentation Root g os B hinit
    let xs := mixedTrace P k Js
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let H := mixedTrace_chronology P k Js seen hSeen
    let L := H.birthLog P hHost hCanon hSeed
    let ty := actualBirthType hinit seen xs
    let M := L.repairMarks offers ∪ extraMarks
    let F := L.asResourceForest.chainForest M
    ∀ (i j : Fin (firstIntroductions seen (timelineVisits P xs)).length) (b d : Bool),
      F.step (L.bornEdge j d) (L.bornEdge i b) → j ∉ L.retainedTwins M →
      ∃ (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ), J ∈ Js ∧
      (∃ pre post, Js = pre ++ J::post ∧ mixedBirthJobTag P k seen Js i = pre.length) ∧
      ∃ (c : Call Root g os B),
        (physicalCall c).parent = some (ty j) ∧
        (timed J.get catalog nextCall k c (prio J (ty i))).2 = true ∧
        (∀ x o, Action.invoke x o ∈ (timed J.get catalog nextCall k c (prio J (ty i))).1 →
          P.kind o ∉ L.retainedBirthTypes M ty) ∧
        ∃ ev : AssayEvidence P L offers M xs,
          ev.block.Sublist xs ∧ ev.block.Sublist (mixedJobTrace P k J) ∧ ev.root = c ∧
          ev.block = (timed J.get catalog nextCall k c (prio J (ty i))).1 ∧
          ev.port.focus = {L.bornEdge j false,L.bornEdge j true} := by
  classical
  intro P xs hHost H L ty M F i j b d hStep hTwin
  let hCa := mixedTrace_causal P k Js (roots,∅) hRootSet
  obtain ⟨u,v,c,o,hx,hLab,hFresh,hFocus,T₀,hParent,hBirth⟩ :=
    H.native_pair_at_chain_link_extra_marks P hHost hCa hCanon hSeed hEnabled hRoots
      offers hOffer extraMarks i j b d hStep hTwin
  have hActual := H.actual_fresh_owner_type P hHost hx hCanon hSeed i hFresh hLab b
  obtain ⟨pre,J,post,old₀,old₁,hJs,hTag,hPos,_⟩ :=
    mixed_fresh_invocation_source_job P k seen Js hSeen hHost hCanon seed hSeed i hx hLab hFresh
  have hJ : J ∈ Js := hJs.symm ▸ List.mem_append_right _ List.mem_cons_self
  have hInv : Action.invoke c o ∈ mixedJobTrace P k J := by
    rw [hPos]
    exact List.mem_append_right _ List.mem_cons_self
  have hRaw : ¬ RawReach J.get P.catalog P.next k J.root J.cutoff := by
    rw [hPrio J hJ]
    apply genuine_rawReach_excluded_by_offer_cap P (prio J) k J.root J.cutoff
    rintro ⟨l,hl,hi,hW,hOrd⟩
    exact hCap J hJ ⟨l,hl,fun T hT => hOffer T (List.mem_toFinset.mp (hi T hT)),hW,hOrd⟩
  obtain ⟨d₀,hd,before,gap,after,hNo,hPass,hBlock⟩ :=
    timed_preceding_block_and_local_raw_bound J.get P.catalog P.next k J.root J.cutoff hRaw hInv
  have hEqFuel := timed_agrees_above_raw_bound J.get P.catalog P.next d₀ d₀ k c
    (J.get o) le_rfl hd hNo
  rw [hEqFuel] at hPass hBlock
  let early := mixedTrace P k pre ++ before
  have hEq : mixedTrace P k Js = early ++ ((timed J.get P.catalog P.next k c (J.get o)).1 ++
      (gap ++ Action.invoke c o :: (after ++ mixedTrace P k post))) := by
    rw [hJs,mixedTrace_append]
    change mixedTrace P k pre ++ ((timed J.get P.catalog P.next k J.root J.cutoff).1 ++
      mixedTrace P k post) = _
    rw [hBlock]
    simp only [early,List.append_assoc,List.cons_append]
  have hTy := canonical_actual_birth_verts hinit hHost H hCanon hSeed
  have hOwn : L.ownsType (L.bornEdge i b) (ty i) := ⟨i,b,rfl,hTy i⟩
  have ho : P.kind o = ty i := L.ownsType_unique hActual hOwn
  have hTime : J.get o = prio J (ty i) := by
    change P.kind o = ty i at ho
    rw [hPrio J hJ]
    change prio J (P.kind o) = prio J (ty i)
    rw [ho]
  rw [hTime] at hEq hPass hBlock
  let block := (timed J.get catalog nextCall k c (prio J (ty i))).1
  have hOld := H.block_context P hHost hCa hEq hCanon hSeed hEnabled hRoots offers hOffer
  have hSub : L.repairMarks offers ⊆ M := Finset.subset_union_left
  have hCor := L.asResourceForest.retain_mono_marks hSub
  have hCon : block ⊆ xs ∧ Chronology P (advance P seen early) block ∧
      (∀ z a, Action.invoke z a ∈ block → P.kind a ∈ offers ∧ L.asEnrollment.admitted (P.kind a)) ∧
      (∀ z a, Action.invoke z a ∈ block → outsideCanonical P L (L.asResourceForest.retain M) z) ∧
      (∀ z a, Action.read z a ∈ block → outsideCanonical P L (L.asResourceForest.retain M) z) :=
    ⟨hOld.1,hOld.2.1,hOld.2.2.1,
    fun z a ha => outsideCanonical_enlarge P L _ _ hCor z (hOld.2.2.2.1 z a ha),
    fun z a ha => outsideCanonical_enlarge P L _ _ hCor z (hOld.2.2.2.2 z a ha)⟩
  have hGet : J.get = prio J ∘ P.kind := hPrio J hJ
  have hCatalog : P.catalog = catalog := rfl
  have hNext : P.next = nextCall := rfl
  have hCon' : let block' := (timed (prio J ∘ P.kind) P.catalog P.next k c (prio J (P.kind o))).1
      block' ⊆ xs ∧ Chronology P (advance P seen early) block' ∧
      (∀ z a, Action.invoke z a ∈ block' → P.kind a ∈ offers ∧ L.asEnrollment.admitted (P.kind a)) ∧
      (∀ z a, Action.invoke z a ∈ block' → outsideCanonical P L (L.asResourceForest.retain M) z) ∧
      (∀ z a, Action.read z a ∈ block' → outsideCanonical P L (L.asResourceForest.retain M) z) := by
    simpa only [block,hGet,ho,hCatalog,hNext] using hCon
  let ev := AssayEvidence.native_pair_marked P L offers M hSub hFocus hParent hBirth hStep hTwin
    hActual (prio J) k hCon' (canonical_catalog_type_injective hinit)
  have hFwd := native_pair_timed_forward_marked P L offers M hSub hFocus hParent hBirth hStep hTwin
    hActual (prio J) k hCon'.2.1 hCon'.2.2.1 hCon'.2.2.2.1
  have hP : T₀ = ty j := offer_eq_of_verts_eq (hBirth.trans (hTy j).symm)
  have hB : ev.block = block := by
    change (timed (prio J ∘ P.kind) P.catalog P.next k c (prio J (P.kind o))).1 = _
    rw [← hGet,ho]
    rfl
  refine ⟨J,hJ,⟨pre,post,hJs,hTag⟩,c,hP ▸ hParent,hPass,?_,ev,?_,?_,rfl,hB,rfl⟩
  · have hh := repair_assay_does_not_invoke_retained_types P L M ty hTy hFwd.2.2
    simpa only [← hGet,ho,hCatalog,hNext] using hh
  · rw [hB]
    change block <+ mixedTrace P k Js
    rw [hEq]
    change block <+ early ++ (block ++ (gap ++ Action.invoke c o :: (after ++ mixedTrace P k post)))
    exact ((List.prefix_append _ _).sublist).trans ((List.suffix_append _ _).sublist)
  · rw [hB]
    change block <+ (timed J.get P.catalog P.next k J.root J.cutoff).1
    rw [hBlock]
    simpa only [List.append_assoc,block,hCatalog,hNext] using (((List.prefix_append block (gap ++ Action.invoke c o :: after)).sublist).trans
      ((List.suffix_append before (block ++ (gap ++ Action.invoke c o :: after))).sublist))

end
end JSP960.TrueFourCycle

