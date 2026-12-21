module

public import TrueFourCycleNativeAnswerGuardedEquivalence
public import TrueFourCycleNativeArbitraryCleanOwner
public import TrueFourCycleNativeEffectiveMarkedAncestry
@[expose] public section

/-! The literal scope selector may depend on the full logical
occurrence. This is needed for within-type hybrids of the marked
covariance telescope. Native and effective catalogue answers
remain equal until the same geometric diagnostic; this does not
identify the different priority arrays themselves. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open AnnotatedProgram MeasureTheory JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C Q Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

structure LiteralSelectorStage (O C Q : Type*) where
  root : C
  horizon : ℝ
  select : O→Q

def LiteralSelectorStage.clockJob (u : LiteralSelectorStage O C Q) (x : Q→ℝ) :
    MixedJob O C ℝ := ⟨x∘u.select,u.root,u.horizon⟩

def arbitraryCatalogueAnswerHistory
    (cat : Call Root g os B→List (Address Root g os B))
    (D : ℕ) : List (LiteralSelectorStage (Address Root g os B) (Call Root g os B) Q) →
    AnnotatedProgram Q ℝ (Action (Call Root g os B) (Address Root g os B)) (List Bool)
  | [] => .stop []
  | J::Js => ((annotatedTimed cat nextCall D J.root J.horizon).relabel J.select).bind
      (fun a=>(arbitraryCatalogueAnswerHistory cat D Js).mapOutcome (List.cons a))

theorem arbitrary_answer_history_runs_mixed_native
    (hinit : ∀ T∈os,Eligible g T) (D : ℕ)
    (Js : List (LiteralSelectorStage (Address Root g os B) (Call Root g os B) Q)) (x : Q→ℝ) :
    ((arbitraryCatalogueAnswerHistory catalog D Js).run x).1 =
      mixedTrace (actualPresentation Root g os B hinit) D (Js.map (fun u=>u.clockJob x)) := by
  induction Js with
  | nil => rfl
  | cons j js ih =>
    simp only [arbitraryCatalogueAnswerHistory,List.map_cons,run_bind,mapOutcome_run,relabel_runs,
      annotatedTimed_runs,LiteralSelectorStage.clockJob,mixedTrace,mixedJobTrace,ih]
    rfl

set_option maxHeartbeats 2600000 in
theorem arbitrary_answer_history_catalogue_guarded_congr
    (cat₁ cat₂ : Call Root g os B→List (Address Root g os B))
    (D : ℕ)
    (Js : List (LiteralSelectorStage (Address Root g os B) (Call Root g os B) Q))
    (x : Q→ℝ)
    (guard : List (Action (Call Root g os B) (Address Root g os B)) →
      Action (Call Root g os B) (Address Root g os B)→Bool)
    (pre : List (Action (Call Root g os B) (Address Root g os B)))
    (hRoot : ∀ J∈Js,cat₁ J.root=cat₂ J.root)
    (hSafe : ∀ c o,Action.invoke c o∈
      ((arbitraryCatalogueAnswerHistory cat₁ D Js).stopAtMarkerGuard guard pre |>.run x).1 →
      cat₁ (nextCall o)=cat₂ (nextCall o)) :
    ((arbitraryCatalogueAnswerHistory cat₁ D Js).stopAtMarkerGuard guard pre).run x =
      ((arbitraryCatalogueAnswerHistory cat₂ D Js).stopAtMarkerGuard guard pre).run x := by
  induction Js generalizing pre with
  | nil => rfl
  | cons J Js ih =>
    let Pᵢ (cat : Call Root g os B→List (Address Root g os B)) :=
      (annotatedTimed cat nextCall D J.root J.horizon).relabel (J.select)
    let tail (cat : Call Root g os B→List (Address Root g os B)) :=
      fun a : Bool=>(arbitraryCatalogueAnswerHistory cat D Js).mapOutcome (List.cons a)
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
      exact (markerGuard_relabel_run guard x pre (J.select)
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
        ((arbitraryCatalogueAnswerHistory cat₁ D Js).stopAtMarkerGuard guard (pre++first.1) |>.run x).1 →
        cat₁ (nextCall o)=cat₂ (nextCall o) := by
        intro c o ho
        apply hSafe c o
        change _∈((((Pᵢ cat₁).bind (tail cat₁)).stopAtMarkerGuard guard pre).run x).1
        rw [markerGuard_bind_run]
        simp only [he,tail,mapOutcome_markerGuard,mapOutcome_run]
        exact List.mem_append_right _ ho
      have hEq := ih (pre++first.1) (fun j hj=>hRoot j (List.mem_cons_of_mem _ hj)) hLater
      simp only [he,tail,mapOutcome_markerGuard,mapOutcome_run]
      exact congrArg (fun z : List (Action (Call Root g os B) (Address Root g os B))×
        (List Bool⊕Action (Call Root g os B) (Address Root g os B))=>
          (first.1++z.1,Sum.map (List.cons a) id z.2)) hEq

set_option maxHeartbeats 2800000 in
theorem arbitrary_selector_actual_and_effective_answers_agree_until_geometry
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (LiteralSelectorStage (Address Root g os B) (Call Root g os B) Q))
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[])
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (x : Q→ℝ) :
    let P := actualPresentation Root g os B hinit
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let guard := sequenceGuard good
    ((arbitraryCatalogueAnswerHistory catalog D Js).stopAtMarkerGuard guard []).run x =
      ((arbitraryCatalogueAnswerHistory (logicalEffectiveCatalog ban) D Js).stopAtMarkerGuard guard []).run x := by
  classical
  intro P good guard
  apply arbitrary_answer_history_catalogue_guarded_congr catalog (logicalEffectiveCatalog ban) D Js x guard []
  · intro J hJ
    exact (logical_effective_catalog_initial_eq ban J.root (hWord J hJ)).symm
  · intro c o ho
    let U := arbitraryCatalogueAnswerHistory catalog D Js
    let xs := ((U.stopAtMarkerGuard guard []).run x).1
    have ho' : Action.invoke c o∈xs := ho
    have hPref : xs<+:(U.run x).1 := U.markerGuard_run_is_prefix guard x []
    have hClean0 : good [] := by
      simp [good,extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
    have hClean : good xs := by
      simpa only [List.nil_append] using
        U.markerGuard_all_available_prefixes_good good x [] hClean0
          (show xs<+:((U.stopAtMarkerGuard (sequenceGuard good) []).run x).1 from ⟨[],by simp [xs,guard]⟩)
    let J := Js.map (fun u=>u.clockJob x)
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
      (arbitrary_answer_history_runs_mixed_native hinit D Js x) ▸ hPref
    obtain ⟨tail,hTail⟩ := hPref'
    have hChron := (hTail ▸ mixedTrace_chronology P D J seen hSeen).prefix P
    have hCa := (hTail ▸ mixedTrace_causal P D J (roots,∅) (fun j hj=>⟨j,hj,rfl⟩)).prefix
    exact (actual_clean_invocation_installs_equal_effective_catalog hinit hChron hCa hCanon hAll hOnRoot
      ban hBan hClean ho').symm

theorem AnnotatedProgram.AllAsks.mapOutcome
    {V E A B' : Type*} {U : AnnotatedProgram Q V E A} {ok : Q→E→Prop}
    (h : AllAsks ok U) (f : A→B') : AllAsks ok (U.mapOutcome f) := by
  induction U with
  | stop _ => trivial
  | emit e p ih => exact ih h
  | ask q e p ih => exact ⟨h.1,fun v=>ih v (h.2 v)⟩

variable {Rep : Type*}

theorem arbitrary_scoped_answer_history_reads_are_real
    (cat : Call Root g os B→List (Address Root g os B)) (hCat : ∀ c,cat c⊆catalog c)
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (LiteralSelectorStage (Address Root g os B) (Call Root g os B)
      (ScopeKeys g os B ban Rep)))
    (hSel : ∀ J∈Js,∀ o,∃ r : Rep,J.select o=predictableScopedReplayClock seed ban o r) :
    AllAsks (isScopedCatalogRead seed ban) (arbitraryCatalogueAnswerHistory cat D Js) := by
  induction Js with
  | nil => trivial
  | cons J Js ih =>
    have h := (annotatedTimed_all_catalogReads cat nextCall D J.root J.horizon).relabel J.select
      (ok':=isScopedCatalogRead seed ban)
      (fun o e ⟨c,hc,he⟩=>by
        obtain ⟨r,hr⟩ := hSel J List.mem_cons_self o
        refine ⟨c,o,hCat c hc,he,?_⟩
        rw [hr]
        rfl)
    exact h.bind (fun a=>(ih (fun K hK=>hSel K (List.mem_cons_of_mem _ hK))).mapOutcome (List.cons a))

set_option maxHeartbeats 2850000 in
theorem clean_arbitrary_effective_reads_unique_logical_owner
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (LiteralSelectorStage (Address Root g os B) (Call Root g os B) (ScopeKeys g os B ban Rep)))
    (hLen : 0<B)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[] ∧ J.root.parent=none)
    (hCap : ∀ J∈Js,D+J.root.history.back.length≤B)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hSel : ∀ J∈Js,∀ o,∃ r : Rep,J.select o=predictableScopedReplayClock seed ban o r)
    (x : ScopeKeys g os B ban Rep→ℝ) :
    let P := actualPresentation Root g os B hinit
    let U := arbitraryCatalogueAnswerHistory (logicalEffectiveCatalog ban) D Js
    let G := U.stopAtMarkerGuard (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) []
    ∀ p∈(G.readProgram.run x).1,∀ q∈(G.readProgram.run x).1,
      (scopedReplayClockPhysical ban p).1=(scopedReplayClockPhysical ban q).1→p.1=q.1 := by
  classical
  intro P U G p hp q hq hSame
  let good := fun xs=>extraSnapshot P seed seen xs=∅
  let A := arbitraryCatalogueAnswerHistory catalog D Js
  let H := A.stopAtMarkerGuard (sequenceGuard good) []
  let Y := Js.map (fun u=>u.clockJob x)
  have hEq : H.run x=G.run x := arbitrary_selector_actual_and_effective_answers_agree_until_geometry hinit
    seed seen ban D Js hRoot (fun J hJ=>(hWord J hJ).1) hCanon hAll hBan x
  have hInit : good [] := by
    simp [good,extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
  have hClean : good (G.run x).1 := by
    simpa only [List.nil_append] using
      U.markerGuard_all_available_prefixes_good good x [] hInit (show (G.run x).1<+:(G.run x).1 by rfl)
  have hPref : (G.run x).1<+:mixedTrace P D Y := by
    rw [←hEq,←arbitrary_answer_history_runs_mixed_native hinit D Js x]
    exact A.markerGuard_run_is_prefix (sequenceGuard good) x []
  have hMap (v : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hv : v∈Y) :
      (physicalCall v.root).focus⊆seed ∧ (v.root.history.back=[] ∧ v.root.parent=none) ∧
        D+v.root.history.back.length≤B := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact ⟨hRoot u hu,hWord u hu,hCap u hu⟩
  have hAsks := (arbitrary_scoped_answer_history_reads_are_real (logicalEffectiveCatalog ban)
    (logical_effective_catalog_subset_raw ban) seed ban D Js hSel).markerGuard (sequenceGuard good) []
  obtain ⟨a,ha,hA⟩ := hAsks.has_event_of_read x hp
  obtain ⟨b,hb,hB⟩ := hAsks.has_event_of_read x hq
  exact actual_clean_mixed_history_unique_type_owner_arbitrary_priorities hinit seed seen ban D Y hLen
    (fun u hu=>(hMap u hu).1) (fun u hu=>(hMap u hu).2.1) (fun u hu=>(hMap u hu).2.2)
    hCanon hAll hBan hPref hClean p q ha hb hA hB hSame

end
end JSP960.TrueFourCycle

