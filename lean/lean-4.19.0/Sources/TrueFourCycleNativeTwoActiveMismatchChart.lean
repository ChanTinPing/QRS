module

public import TrueFourCycleNativeOccurrenceSchedule
@[expose] public section

/-! The old read of the pivot with a different logical owner can
trigger the actual diagnostic while both active marker paths are
retained. All original old payment marks remain in a single
decoded physical scaffold. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation InvocationProgram
open scoped List
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B n : ℕ}

set_option maxHeartbeats 4400000 in
theorem actual_two_active_selector_mismatch_concrete_chart
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (seen : Finset ℕ)
    (ban offers : Finset Offer) (hAll : within seen g.toFinset=seed)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hPos : 0<seed.card) (a : ℕ) (hSparse : ∀ U,(within U seed).card≤a*U.card)
    (hInitial : seen.card≤2*seed.card) (D : ℕ) (hD : D≤B) (hB : 0<B)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus)
    (hJs : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[])
    (roots : Set (Call Root g os B)) (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (old localTrace : CatalogTape Root g os B)
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (hOldClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen old=∅)
    (hCa : Causal nextCall (roots,∅) old) (hSub : localTrace⊆old)
    (M : Finset Edge) (hM : M⊆ordinaryPhysicalSnapshot (actualPresentation Root g os B hinit) seed seen old)
    (A T : DeclaredMarkerBlock (Root:=Root) (g:=g) (os:=os) (B:=B) hinit seed D)
    (hRA : A.start∈roots) (hRT : T.start∈roots) (hAParent : A.start.parent=none)
    (r : Call Root g os B) (hr : (physicalCall r).focus⊆seed) (hWord : r.history.back=[] ∧ r.parent=none)
    (hLocal : Causal nextCall ({r},∅) localTrace)
    (hDepth : ∀ c o,Action.invoke c o∈localTrace→c.history.back.length<B)
    (c : Call Root g os B) (o : Address Root g os B)
    (hRead : Action.read c o∈localTrace)
    (hSame : o.2=A.pivot.2)
    (hDifferent : logicalMarkerOf seed ban o≠logicalMarkerOf seed ban A.pivot) :
    ∃ (boundary : CatalogTape Root g os B) (b j u : ℕ)
      (code : CappedShapeCode n seed.card b j u ((2*a+15)*1+M.card))
      (F : LabelledPlane PhysicalShapeNode) (marks X : Finset Edge),
      boundary<+:old++A.actions++T.actions ∧ old<+:boundary ∧
      j=0 ∧ u=1 ∧ b≤((2*a+15)*1+M.card)*(D+1) ∧ M⊆marks ∧
      marks.card≤(2*a+15)*1+M.card ∧ decodeCappedShape seed seen code=some (F,marks,X) ∧
      X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset := by
  classical
  let P := actualPresentation Root g os B hinit
  have hPre : Chronology P seen old := by
    obtain ⟨tail,hTail⟩ := hOld
    exact (hTail.symm ▸ mixedTrace_chronology P D Js seen hSeen).prefix P
  have hADepth : ∀ c o,Action.invoke c o∈A.actions→c.history.back.length<B :=
    fun c o h=>((A.prefix_contains_local_block hinit seed D A.actions ⟨[],by simp⟩ c o h).2).trans_le hD
  have hOne := selector_mismatch_with_declared_active_mark_forces_joint_extra hinit hPre hCa hSub
    hCanon hAll hRoots ban hBan r A.start hr hRA hWord ⟨A.startWord,hAParent⟩ hLocal hB
    hDepth hADepth hRead A.ancestry hSame hDifferent
  have hAroot : ∀ m∈[A,T],m.start∈roots := by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact hRA
    · exact hRT
  have hShape : Chronology P seen ((old++A.actions)++T.actions) := by
    have hH := (actual_append_declared_marker_blocks_chronological hinit seed seen D hAll roots old
      hPre hCa [A,T] hAroot).1
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using hH
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset := fun e he=>
    List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  have hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
  have hIncl := extraSnapshot_monotone_append P hHost hShape hCanon hSeed
  have hWhole : extraSnapshot P seed seen (old++[A,T].flatMap DeclaredMarkerBlock.actions)≠∅ := by
    intro h
    have h' : extraSnapshot P seed seen ((old++A.actions)++T.actions)=∅ := by
      simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using h
    have hf := Finset.card_le_card hIncl
    rw [h',Finset.card_empty] at hf
    exact hOne (Finset.card_eq_zero.mp (Nat.le_zero.mp hf))
  obtain ⟨boundary,b,j,u,code,F,marks,X,hPrefix,hEarlier,hj,hu,hbnd,hKeep,hMarks,hDecode,hCard,hSubX⟩ :=
    all_existing_old_marks_in_paired_actual_first_extra_chart hinit seed seen ban offers hAll hCanon hN
      hBan hPos a hSparse hInitial D hD Js hSeen hJs roots hRoots old hOld hCa [A,T] hAroot
      M hM hOldClean hWhole
  exact ⟨boundary,b,j,u,code,F,marks,X,by
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using hPrefix,
    hEarlier,hj,hu,hbnd,hKeep,hMarks,hDecode,hCard,hSubX⟩

end
end JSP960.TrueFourCycle

