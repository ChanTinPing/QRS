module

public import TrueFourCycleNativeGuardedTimedCatalog
public import TrueFourCycleNativeLogicalEffectiveCleanCatalog
@[expose] public section

/-! The stopped effective replay has exactly the same observed
prefix as the predictably reindexed raw scanner. Past the
diagnostic it uses its truncated private catalogue, and the
equality does not claim physical cleanliness of that suffix. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def scopedCatalogueHistory
    (cat : Call Root g os B→List (Address Root g os B))
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ) :
    List (PhysicalTimedStage (Call Root g os B) Rep) →
    AnnotatedProgram (ScopeKeys g os B ban Rep) ℝ
      (Action (Call Root g os B) (Address Root g os B)) Unit
  | [] => .stop ()
  | J::Js => ((annotatedTimed cat nextCall D J.root J.horizon).relabel
      (scopedStageClock seed ban J)).bind (fun _=>scopedCatalogueHistory cat seed ban D Js)

theorem scopedCatalogueHistory_native
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep)) :
    scopedCatalogueHistory catalog seed ban D Js=scopedTimedHistory seed ban D Js := by
  induction Js with
  | nil => rfl
  | cons J Js ih => simp only [scopedCatalogueHistory,scopedTimedHistory,ih]

set_option maxHeartbeats 2600000 in
theorem scopedCatalogueHistory_guarded_congr
    (cat₁ cat₂ : Call Root g os B→List (Address Root g os B))
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (x : ScopeKeys g os B ban Rep→ℝ)
    (guard : List (Action (Call Root g os B) (Address Root g os B)) →
      Action (Call Root g os B) (Address Root g os B)→Bool)
    (pre : List (Action (Call Root g os B) (Address Root g os B)))
    (hRoot : ∀ J∈Js,cat₁ J.root=cat₂ J.root)
    (hSafe : ∀ c o,Action.invoke c o∈
      ((scopedCatalogueHistory cat₁ seed ban D Js).stopAtMarkerGuard guard pre |>.run x).1 →
      cat₁ (nextCall o)=cat₂ (nextCall o)) :
    ((scopedCatalogueHistory cat₁ seed ban D Js).stopAtMarkerGuard guard pre).run x =
      ((scopedCatalogueHistory cat₂ seed ban D Js).stopAtMarkerGuard guard pre).run x := by
  induction Js generalizing pre with
  | nil => rfl
  | cons J Js ih =>
    let Pᵢ (cat : Call Root g os B→List (Address Root g os B)) :=
      (annotatedTimed cat nextCall D J.root J.horizon).relabel (scopedStageClock seed ban J)
    let tail (cat : Call Root g os B→List (Address Root g os B)) :=
      fun _ : Bool=>scopedCatalogueHistory cat seed ban D Js
    have hAll₁ : ∀ c o,Action.invoke c o∈((Pᵢ cat₁).stopAtMarkerGuard guard pre |>.run x).1 →
        cat₁ (nextCall o)=cat₂ (nextCall o) := by
      intro c o ho
      exact hSafe c o (first_stopped_bind_log_subset guard x pre (Pᵢ cat₁) (tail cat₁) ho)
    have hFirst : ((Pᵢ cat₁).stopAtMarkerGuard guard pre).run x =
        ((Pᵢ cat₂).stopAtMarkerGuard guard pre).run x := by
      unfold Pᵢ
      rw [markerGuard_relabel_run,markerGuard_relabel_run]
      apply guardedTimed_congr_at_entered_callers cat₁ cat₂ nextCall _ guard D J.root J.horizon pre
        (hRoot J List.mem_cons_self)
      intro c o ho
      apply hAll₁ c o
      exact (markerGuard_relabel_run guard x pre (scopedStageClock seed ban J)
        (annotatedTimed cat₁ nextCall D J.root J.horizon)).symm ▸ ho
    let first := ((Pᵢ cat₁).stopAtMarkerGuard guard pre).run x
    change (((Pᵢ cat₁).bind (tail cat₁)).stopAtMarkerGuard guard pre).run x =
      (((Pᵢ cat₂).bind (tail cat₂)).stopAtMarkerGuard guard pre).run x
    rw [markerGuard_bind_run,markerGuard_bind_run,←hFirst]
    cases hF : first.2 with
    | inr e =>
      have he : ((Pᵢ cat₁).stopAtMarkerGuard guard pre |>.run x).2=.inr e := hF
      simp only [he]
    | inl a =>
      have he : ((Pᵢ cat₁).stopAtMarkerGuard guard pre |>.run x).2=.inl a := hF
      have hLater : ∀ c o,Action.invoke c o∈
        ((scopedCatalogueHistory cat₁ seed ban D Js).stopAtMarkerGuard guard (pre++first.1) |>.run x).1 →
        cat₁ (nextCall o)=cat₂ (nextCall o) := by
        intro c o ho
        apply hSafe c o
        change _∈((((Pᵢ cat₁).bind (tail cat₁)).stopAtMarkerGuard guard pre).run x).1
        rw [markerGuard_bind_run]
        simp only [he]
        exact List.mem_append_right _ ho
      have hEq := ih (pre++first.1) (fun j hj=>hRoot j (List.mem_cons_of_mem _ hj)) hLater
      simp only [he,tail]
      exact congrArg (fun z : List (Action (Call Root g os B) (Address Root g os B))×
        (Unit⊕Action (Call Root g os B) (Address Root g os B))=>(first.1++z.1,z.2)) hEq

set_option maxHeartbeats 2800000 in
theorem actual_scoped_geometry_and_effective_stop_are_identical
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[])
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (x : ScopeKeys g os B ban Rep→ℝ) :
    let P := actualPresentation Root g os B hinit
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let guard := sequenceGuard good
    ((scopedTimedHistory seed ban D Js).stopAtMarkerGuard guard []).run x =
      ((scopedCatalogueHistory (logicalEffectiveCatalog ban) seed ban D Js).stopAtMarkerGuard guard []).run x := by
  classical
  intro P good guard
  rw [←scopedCatalogueHistory_native seed ban D Js]
  apply scopedCatalogueHistory_guarded_congr catalog (logicalEffectiveCatalog ban) seed ban D Js x guard []
  · intro J hJ
    exact (logical_effective_catalog_initial_eq ban J.root (hWord J hJ)).symm
  · intro c o ho
    let U := scopedTimedHistory seed ban D Js
    let xs := ((U.stopAtMarkerGuard guard []).run x).1
    have ho' : Action.invoke c o∈xs := by simpa only [scopedCatalogueHistory_native] using ho
    have hPref : xs<+:(U.run x).1 := U.markerGuard_run_is_prefix guard x []
    have hClean0 : good [] := by
      simp [good,extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
    have hClean : good xs := by
      simpa only [List.nil_append] using
        U.markerGuard_all_available_prefixes_good good x [] hClean0
          (show xs<+:((U.stopAtMarkerGuard (sequenceGuard good) []).run x).1 from ⟨[],by simp [xs,guard]⟩)
    let J := Js.map (fromScopedStage seed ban x)
    let roots : Set (Call Root g os B) := {c | ∃ j∈J,j.root=c}
    have hMapped (j : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hj : j∈J) :
        (P.data j.root).focus⊆seed := by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
      exact hRoot u hu
    have hOnRoot : ∀ c∈roots,(physicalCall c).focus⊆seed := by
      intro c hc
      obtain ⟨j,hj,rfl⟩ := hc
      exact hMapped j hj
    have hSeen : ∀ j∈J,coversFocus seen (P.data j.root).focus := by
      intro j hj a ha
      have hA : a∈within seen g.toFinset := hAll.symm ▸ hMapped j hj ha
      exact (Finset.mem_filter.mp hA).2
    have hPref' : xs<+:mixedTrace P D J :=
      (scopedTimedHistory_run_is_actual_mixed hinit seed ban D Js x) ▸ hPref
    obtain ⟨tail,hTail⟩ := hPref'
    have hChron := (hTail ▸ mixedTrace_chronology P D J seen hSeen).prefix P
    have hCa := (hTail ▸ mixedTrace_causal P D J (roots,∅) (fun j hj=>⟨j,hj,rfl⟩)).prefix
    exact (actual_clean_invocation_installs_equal_effective_catalog hinit hChron hCa hCanon hAll hOnRoot
      ban hBan hClean ho').symm

end
end JSP960.TrueFourCycle

