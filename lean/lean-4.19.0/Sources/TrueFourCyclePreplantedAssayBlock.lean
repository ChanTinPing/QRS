module

public import TrueFourCyclePreplantedAssayForward
@[expose] public section

/-! Recover the exact original payment evidence with an executable
named core. Only the native off-core block is shown to avoid the
disabled-relative-to-seed types; this is not a whole-history assertion. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation InvocationProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 1200000 in
theorem preplanted_block_context_native_pair
    (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full block early late : List (Action C O)}
    {roots : Set C} (H : Chronology P seen full) (hc : Causal P.next (roots,∅) full)
    (hEq : full=early++(block++late))
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (hKinds : ∀ T∈os,enabled seed T=true ∨ faceEdges T⊆seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers) (marks : Finset Edge)
    (hM : (H.birthLog P hHost hCanon hSeed).repairMarks offers ⊆ marks)
    {root : C} {i j : Fin (firstIntroductions seen (timelineVisits P full)).length}
    {b d : Bool} {A T₀ : Offer}
    (prio : Offer→ℝ) (fuel : ℕ)
    (hBlock : block=(timed (prio∘P.kind) P.catalog P.next fuel root (prio A)).1) :
    let L := H.birthLog P hHost hCanon hSeed
    let core := L.asResourceForest.retain marks
    (P.data root).focus={L.bornEdge j false,L.bornEdge j true} →
    (P.data root).parent=some T₀ → faceVerts T₀=L.birthVertices j →
    (L.asResourceForest.chainForest marks).step (L.bornEdge j d) (L.bornEdge i b) →
    j∉L.retainedTwins marks → L.ownsType (L.bornEdge i b) A →
    block⊆full ∧ Chronology P (advance P seen early) block ∧
      (∀ c o, Action.invoke c o∈block → P.kind o∈offers ∧ L.asEnrollment.admitted (P.kind o)) ∧
      (∀ c o, Action.invoke c o∈block → outsideCanonical P L core c) ∧
      (∀ c o, Action.read c o∈block → outsideCanonical P L core c) := by
  classical
  intro L core hF hPar hBirth hStep hTwin hA
  have hAll := preplanted_outside_orientation P hHost H hc hCanon hSeed hKinds hRoots offers hOffer
  have hLarge := L.asResourceForest.retain_mono_marks hM
  have hLog := H.birthLog_enrolled P hHost hCanon hSeed
  have hSub : block⊆full := fun a ha => hEq.symm ▸ List.mem_append_right _ (List.mem_append_left _ ha)
  have hTran : Chronology P (advance P seen early) block :=
    (hEq ▸ H : Chronology P seen (early++(block++late))).suffix.prefix P
  have hInvoke (c : C) (o : O) (h : Action.invoke c o∈block) : outsideCanonical P L core c :=
    outsideCanonical_enlarge P L _ _ hLarge c (hAll.2 c o (hSub h))
  have hRead (c : C) (o : O) (h : Action.read c o∈block) : outsideCanonical P L core c :=
    outsideCanonical_enlarge P L _ _ hLarge c (hAll.1 c o (hSub h))
  have hNative := native_pair_root_healthy_marked P L offers marks hM hF hPar hBirth hStep hTwin
  have hFresh : ∀ e∈(P.data root).focus,e∉L.seed := by
    intro e he
    rw [hF] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact L.bornEdge_not_seed j false
    · exact L.bornEdge_not_seed j true
  have hPresent (c : C) (o : O) (ho : Action.invoke c o∈block) :
      P.kind o∈os := (P.sound c o (H.invoked_face_known P (hSub ho)).1).1
  have hC : Causal P.next ({root},∅) block := hBlock.symm ▸ timed_causal _ _ _ _ _ _ ({root},∅) rfl
  have hAd :
      ∀ c o,Action.invoke c o∈block → P.kind o∈offers ∧ L.asEnrollment.admitted (P.kind o) := by
    exact (retained_assay_forward_preplanted P L core offers
      (L.repairMarks_in_larger_core offers marks hM)
      (L.asResourceForest.retain_closed marks) hTran hC hNative hFresh
      (fun c o ho => ⟨hOffer _ (hPresent c o ho),
        hLog.symm ▸ (H.invoked_face_known P (hSub ho)).2,hHost _ (hPresent c o ho)⟩)
      (fun c o ho => hKinds _ (hPresent c o ho)) hInvoke
      (fun o ho l hl hp s =>
        native_pair_no_retained_other_child_marked P L marks hF hStep hTwin hA
           (fun he => (timed_invocation_below_top (prio∘P.kind) P.catalog P.next fuel root (prio A)
            (hBlock ▸ ho)).ne (congrArg prio he)) l hl hp s)).1
  exact ⟨hSub,hTran,hAd,hInvoke,hRead⟩

end
end JSP960.TrueFourCycle

