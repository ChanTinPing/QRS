module

public import TrueFourCyclePreplantedAssayLink
public import TrueFourCyclePreplantedAssayBlock
public import TrueFourCycleStoppedMixedAssayPosition
@[expose] public section

/-! The actual stopped native pair extraction survives preplanting:
the true core chronology stays in the source job and the paid witness
is a genuine full-fuel, correctly banned off-core block. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section

set_option maxHeartbeats 2200000 in
theorem canonical_preplanted_stopped_native_pair_evidence
    {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T)
    (k : ℕ) (seen : Finset ℕ) (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (roots : Set (Call Root g os B)) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hSeen : ∀ J ∈ Js, coversFocus seen (physicalCall J.root).focus)
    (prio : MixedJob (Address Root g os B) (Call Root g os B) ℝ → Offer → ℝ)
    (hPrio : ∀ J ∈ Js, J.get = fun o => prio J o.2.val)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset)
    (hKinds : ∀ T ∈ os, enabled seed T = true ∨ faceEdges T⊆seed)
    (hRoots : ∀ c ∈ roots, (physicalCall c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (hCap : ∀ J ∈ Js, ¬ rawOfferWalkWithin offers (prio J) k)
    (extraMarks : Finset Edge)
    (xs : List (Action (Call Root g os B) (Address Root g os B)))
    (hPrefix : xs <+: mixedTrace (actualPresentation Root g os B hinit) k Js)
    (hDepth : ∀ J ∈ Js, k+J.root.history.back.length ≤ B+1) :
    let P := actualPresentation Root g os B hinit
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let H : Chronology P seen xs := by
      obtain ⟨r,hr⟩ := hPrefix
      exact Chronology.prefix P (hr.symm ▸ mixedTrace_chronology P k Js seen hSeen)
    let L := H.birthLog P hHost hCanon hSeed
    let ty := actualBirthType hinit seen xs
    let M := L.repairMarks offers ∪ extraMarks
    let F := L.asResourceForest.chainForest M
    ∀ (i j : Fin (firstIntroductions seen (timelineVisits P xs)).length) (b d : Bool),
      F.step (L.bornEdge j d) (L.bornEdge i b) → j ∉ L.retainedTwins M →
      ∃ (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ), J ∈ Js ∧
      (∃ pre post, Js = pre ++ J::post ∧ mixedBirthJobTag P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix i) = pre.length) ∧
      ∃ (c : Call Root g os B),
        (physicalCall c).parent = some (ty j) ∧
        (timed J.get catalog nextCall k c (prio J (ty i))).2 = true ∧
        (∀ x o, Action.invoke x o ∈ (timed J.get catalog nextCall k c (prio J (ty i))).1 →
          P.kind o ∉ L.retainedBirthTypes M ty) ∧
        ∃ ev : AssayEvidence P L offers M xs,
          ev.block.Sublist xs ∧ ev.block.Sublist (mixedJobTrace P k J) ∧ ev.root = c ∧
          ev.block = (timed J.get catalog nextCall k c (prio J (ty i))).1 ∧
          ev.port.focus = {L.bornEdge j false,L.bornEdge j true} ∧
          (∀ z a,Action.read z a∈ev.block → ∀ e∈(P.data z).focus,e∉L.seed) := by
  classical
  intro P hHost H L ty M F i j b d hStep hTwin
  have hCa : Causal P.next (roots,∅) xs := by
    obtain ⟨r,hr⟩ := hPrefix
    exact Causal.prefix (hr.symm ▸ mixedTrace_causal P k Js (roots,∅) hRootSet)
  obtain ⟨u,v,c,o,hx,hLab,hFresh,hFocus,T₀,hParent,hBirth⟩ :=
    native_pair_at_preplanted_chain_link P hHost H hCa hCanon hSeed hKinds hRoots
      offers hOffer extraMarks i j b d hStep hTwin
  have hActual := H.actual_fresh_owner_type P hHost hx hCanon hSeed i hFresh hLab b
  obtain ⟨pre,J,post,old₀,old₁,hJs,hTag,hPos,hU⟩ :=
    stopped_actual_fresh_birth_source_job P k Js seen hPrefix hSeen hHost hCanon seed hSeed i hx hLab hFresh
  have hJ : J ∈ Js := hJs.symm ▸ List.mem_append_right _ List.mem_cons_self
  have hRaw : ¬ RawReach J.get P.catalog P.next k J.root J.cutoff := by
    rw [hPrio J hJ]
    apply genuine_rawReach_excluded_by_offer_cap P (prio J) k J.root J.cutoff
    rintro ⟨l,hl,hi,hW,hOrd⟩
    exact hCap J hJ ⟨l,hl,fun T hT => hOffer T (List.mem_toFinset.mp (hi T hT)),hW,hOrd⟩
  have hN : (mixedJobTrace P k J).Nodup := by
    have hh := timed_canonical_book_nodup J.get k J.cutoff [J.root] (by simp)
      (by intro c hc; simpa only [List.mem_singleton.mp hc] using hDepth J hJ)
    cases hbit : (timed J.get catalog nextCall k J.root J.cutoff).2 <;>
      simpa only [timedBook,hbit,if_true,if_false,List.append_nil,mixedJobTrace,P] using hh
  obtain ⟨hPass,before,gap,hBefore⟩ := actual_stopped_source_assay_at_split P k J hRaw hN hPos
  let early := mixedTrace P k pre ++ before
  have hEq : xs = early ++ ((timed J.get P.catalog P.next k c (J.get o)).1 ++
      (gap ++ Action.invoke c o :: v)) := by
    rw [hx,hU,hBefore]
    simp only [early,List.append_assoc]
  have hBlock : mixedJobTrace P k J = before ++ ((timed J.get P.catalog P.next k c (J.get o)).1 ++
      (gap ++ Action.invoke c o :: old₁)) := by
    rw [hPos,hBefore]
    simp only [List.append_assoc]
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
  have hSub : L.repairMarks offers ⊆ M := Finset.subset_union_left
  have hGet : J.get = prio J ∘ P.kind := hPrio J hJ
  have hCon' : let block' := (timed (prio J ∘ P.kind) P.catalog P.next k c (prio J (P.kind o))).1
      block' ⊆ xs ∧ Chronology P (advance P seen early) block' ∧
      (∀ z a, Action.invoke z a ∈ block' → P.kind a ∈ offers ∧ L.asEnrollment.admitted (P.kind a)) ∧
      (∀ z a, Action.invoke z a ∈ block' → outsideCanonical P L (L.asResourceForest.retain M) z) ∧
      (∀ z a, Action.read z a ∈ block' → outsideCanonical P L (L.asResourceForest.retain M) z) := by
    have hB₀ : block=(timed (prio J ∘ P.kind) P.catalog P.next k c (prio J (P.kind o))).1 := by
      simp only [block,←hGet,ho]
      rfl
    rw [←hB₀]
    exact preplanted_block_context_native_pair P hHost H hCa (block:=block)
      (early:=early) (late:=gap++Action.invoke c o::v) hEq hCanon hSeed hKinds hRoots offers hOffer M hSub
      (T₀:=T₀) (prio J) k hB₀ hFocus hParent hBirth hStep hTwin hActual
  let ev := AssayEvidence.native_pair_marked P L offers M hSub hFocus hParent hBirth hStep hTwin
    hActual (prio J) k hCon' (canonical_catalog_type_injective hinit)
  have hFwd := native_pair_timed_forward_marked P L offers M hSub hFocus hParent hBirth hStep hTwin
    hActual (prio J) k hCon'.2.1 hCon'.2.2.1 hCon'.2.2.2.1
  have hP : T₀ = ty j := offer_eq_of_verts_eq (hBirth.trans (hTy j).symm)
  have hB : ev.block = block := by
    change (timed (prio J ∘ P.kind) P.catalog P.next k c (prio J (P.kind o))).1 = _
    rw [← hGet,ho]
    rfl
  refine ⟨J,hJ,⟨pre,post,hJs,hTag⟩,c,hP ▸ hParent,hPass,?_,ev,?_,?_,rfl,hB,rfl,?_⟩
  · have hh := repair_assay_does_not_invoke_retained_types P L M ty hTy hFwd.2.2
    simpa only [← hGet,ho] using hh
  · rw [hB]
    rw [hEq]
    change block <+ early ++ (block ++ (gap ++ Action.invoke c o :: v))
    exact ((List.prefix_append _ _).sublist).trans ((List.suffix_append _ _).sublist)
  · rw [hB]
    rw [hBlock]
    simpa only [List.append_assoc] using (((List.prefix_append block (gap ++ Action.invoke c o :: old₁)).sublist).trans
      ((List.suffix_append before (block ++ (gap ++ Action.invoke c o :: old₁))).sublist))


  · intro z a hRead
    let Good (z : Call Root g os B) : Prop := ∀ e∈(P.data z).focus,e∉L.seed
    have hGood : Good c := by
      intro e he
      rw [hFocus] at he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact L.bornEdge_not_seed j false
      · exact L.bornEdge_not_seed j true
    have hCx : Causal P.next ({c},∅) ev.block := by
      rw [hB]
      exact timed_causal _ _ _ _ _ _ ({c},∅) rfl
    have hStepGood (z : Call Root g os B) (a : Address Root g os B)
        (ha : Action.invoke z a∈ev.block) (_hG : Good z) : Good (P.next a) := by
      have ha' : Action.invoke z a∈(timed (prio J∘P.kind) P.catalog P.next k c (prio J (P.kind o))).1 := by
        rw [←hGet,ho]
        change Action.invoke z a ∈ block
        exact hB ▸ ha
      obtain ⟨l,_,_,hf,_⟩ := hFwd.2.2 z a ha'
      intro e he
      rw [hf] at he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact L.bornEdge_not_seed l false
      · exact L.bornEdge_not_seed l true
    exact (hCx.good_callers (G:=Good) (⟨fun _ h => h.symm ▸ hGood,by simp⟩ : ReadyGood Good ({c},∅))
      hStepGood).1 z a hRead

end
end JSP960.TrueFourCycle

