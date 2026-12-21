module

public import TrueFourCycleNativeLateRosterActualCheck
@[expose] public section

/-! Use a literal index of the mixed stopped program rather
than naming a decomposition of its phase list by hand. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

set_option maxHeartbeats 3100000 in
theorem indexed_actual_cut_row_has_read_only_positive_assay
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (ban : Finset Offer) (k : ℕ)
    (x : ScopeKeys g os B ban Rep→ℝ) (Js : List (ScopedStage Root g os B Rep))
    (guard : List (ScopedAct Root g os B)→ScopedAct Root g os B→Bool)
    (j : Fin Js.length) (c : Call Root g os B) (a : Address Root g os B) :
    let U := scopedCatalogueAnswerHistory catalog seed ban k Js
    let G := U.stopAtMarkerGuard guard []
    let J := Js[j.val]
    let key := scopedStageClock seed ban J
    let L := (G.queryProgram.run x).1
    let P := actualPresentation Root g os B hinit
    let jobs := Js.map (fromScopedStage seed ban x)
    let i : Fin jobs.length := ⟨j.val,by simp only [jobs,List.length_map]; exact j.isLt⟩
    ¬RawReach (x∘key) catalog nextCall k J.root J.horizon →
    Action.invoke c a∈cutMixedJobBlocks P k jobs (G.run x).1.length i →
    key a∈L ∧ capturedAssayCheck catalog nextCall k c key (key a) (G.run x).1
      (L.map (fun p=>(p,x p))) := by
  intro U G J key L P jobs i hRaw hAt
  let before := Js.take j.val
  let after := Js.drop (j.val+1)
  have hJs : Js=before++J::after := by
    conv_lhs => rw [←List.take_append_drop j.val Js]
    rw [List.drop_eq_getElem_cons j.isLt]
  have hBefore : before.length=j.val := List.length_take_of_le j.isLt.le
  let jobs' := (before++J::after).map (fromScopedStage seed ban x)
  let i' : Fin jobs'.length := ⟨before.length,by
    simp only [jobs',List.length_map,List.length_append,List.length_cons]; omega⟩
  have hJobs : jobs=jobs' := congrArg (List.map (fromScopedStage seed ban x)) hJs
  have hI : Fin.cast (congrArg List.length hJobs) i=i' := by
    apply Fin.ext
    change j.val=before.length
    exact hBefore.symm
  have hTrace : (G.run x).1=(((scopedCatalogueAnswerHistory catalog seed ban k
      (before++J::after)).stopAtMarkerGuard guard []).run x).1 := by
    exact congrArg (fun w=>(((scopedCatalogueAnswerHistory catalog seed ban k w).stopAtMarkerGuard guard []).run x).1) hJs
  have hAt' : Action.invoke c a∈cutMixedJobBlocks P k jobs' (G.run x).1.length i' := by
    rwa [cutMixedJobBlocks_cast P k _ hJobs i,hI] at hAt
  rw [hTrace] at hAt'
  have hV := captured_row_in_actual_cut_block_has_observable_positional_check hinit seed ban k x
    before after J guard c a hRaw hAt'
  have hRead : L=(((scopedCatalogueAnswerHistory catalog seed ban k (before++J::after)).stopAtMarkerGuard
      guard []).queryProgram.run x).1 := by
    exact congrArg (fun w=>(((scopedCatalogueAnswerHistory catalog seed ban k w).stopAtMarkerGuard guard []).queryProgram.run x).1) hJs
  change key a∈L ∧ _
  rw [hTrace,hRead]
  exact hV

end
end JSP960.TrueFourCycle
