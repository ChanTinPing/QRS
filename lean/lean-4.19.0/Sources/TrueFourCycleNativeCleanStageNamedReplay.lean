module

public import TrueFourCycleNativeRoutedNamedInvocations
public import TrueFourCycleNativeLateGlobalSweepAlias
public import TrueFourCycleNativeOwnedObservable
@[expose] public section

/-! Conditional on one clean shared physical ledger and its actual
pivot owner, the routed occurrence scan and the genuine scan on that
tape enter exactly the same named physical faces, in the same order. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram Set JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem timed_history_congr_on_actual_reads {C O : Type*}
    (x y : O→ℝ) (cat : C→List O) (next : O→C) (q : ℕ) (c : C) (t : ℝ)
    (h : ∀ d a,Action.read d a∈(timed x cat next q c t).1 → x a=y a) :
    timed x cat next q c t=timed y cat next q c t := by
  let U := annotatedTimed cat next q c t
  have hObs := annotatedTimed_observed x cat next q c t
  have hL (a : O) (ha : a∈(U.queryProgram.run x).1) : x a=y a := by
    let proj : Observed O (Action C O)→Option O := fun z=>match z with
      | .inl _=>none
      | .inr a=>some a.1
    have exactQueries (J : AnnotatedProgram O ℝ (Action C O) Bool) :
        (J.queryProgram.run x).1=(J.observedRun x).1.filterMap proj := by
      induction J with
      | stop a => rfl
      | emit e J ih => simpa only [queryProgram,observedRun,List.filterMap_cons,proj] using ih
      | ask q e J ih =>
        simp only [queryProgram,observedRun,BookSingleSurvival.Program.run,List.filterMap_cons,proj,ih]
    rw [exactQueries U,congrArg Prod.fst hObs] at ha
    obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    cases b with
    | read d o =>
      change some o=some a at he
      have hO : o=a := Option.some.inj he
      exact hO ▸ h d o hb
    | invoke d o => cases he
  have hh := annotated_run_of_agree_on_queries U x y hL
  exact (annotatedTimed_runs x cat next q c t).symm.trans
    (hh.trans (annotatedTimed_runs y cat next q c t))

variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

set_option maxHeartbeats 18500000 in
theorem clean_raw_owner_stage_same_named_invocations
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (s : OrdinalPivotSelector) (x : ScopeKeys g os B ban Bool→ℝ)
    (pivot : EffectiveScopedBase g os B ban) (q : ℕ)
    (a : Call Root g os B) (t : ℝ)
    (hFocus : (physicalCall a).focus⊆seed) (hStart : a.history.back=[])
    (hCap : q≤B) (hSup : supportedFocus a)
    (whole : CatalogTape Root g os B) (roots : Set (Call Root g os B))
    (hChron : Chronology (actualPresentation Root g os B hinit) seen whole)
    (hCa : Causal nextCall (roots,∅) whole)
    (hRoot : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen whole=∅) :
    let scope := logicalMarkerOf (Root:=Root) seed ban
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let p : Address Root g os B→ℝ := fun o=>x (scope o,s.pick phys (raw pivot) o.2)
    let E : EffectiveScopedBase g os B ban→ℝ :=
      fun u=>x (u,s.pick (groupedClockOrdinal raw phys localOrd) pivot u)
    let old := (timed p catalog nextCall q a t).1
    old⊆whole →
    (∀ c o,Action.read c o∈whole → o.2=raw pivot → scope o=pivot) →
    projectedInvokes (routedNamedInvokeKey ban)
      (timed (E∘realRoutedEffectiveKey ban) (realRoutedEffectiveCatalogue ban)
        (realRoutedEffectiveNext ban) q (.inl a) t).1=projectedInvokes (originalNamedInvokeKey ban) old := by
  classical
  intro scope raw p E old hSub hOwner
  have hCat (c : Call Root g os B) (o : Address Root g os B) (ho : Action.invoke c o∈old) :
      catalog (nextCall o)=logicalEffectiveCatalog ban (nextCall o) :=
    (actual_clean_invocation_installs_equal_effective_catalog hinit hChron hCa hCanon hAll hRoot
      ban hBan hClean (hSub ho)).symm
  have hSame := timed_congr_on_actual_entered_catalogues catalog (logicalEffectiveCatalog ban)
    nextCall p q a t (logical_effective_catalog_initial_eq ban a hStart).symm hCat
  have hClocks : timed p (logicalEffectiveCatalog ban) nextCall q a t=
      timed (E∘scope) (logicalEffectiveCatalog ban) nextCall q a t := by
    apply timed_history_congr_on_actual_reads
    intro c o ho
    have ho' : Action.read c o∈old := by rwa [←hSame] at ho
    have hRaw : raw (scope o)=o.2 := rawMarkerOf_logicalMarkerOf seed ban o
    have hSel : raw (scope o)≠raw pivot∨scope o=pivot := by
      by_cases hh : o.2=raw pivot
      · exact .inr (hOwner _ _ (hSub ho') hh)
      · exact .inl (fun he=>hh (hRaw.symm.trans he))
    have hEq := grouped_ordinal_pick_of_read_without_pivot_alias raw phys localOrd s (scope o) pivot hSel
    exact congrArg (fun w=>x (scope o,w)) ((congrArg (s.pick phys (raw pivot)) hRaw).symm.trans hEq.symm)
  have hr := (routed_named_invocations_equal_original_logical_catalogue hinit seed seen ban hAll hBan
    E q a t hSup hFocus (by rw [hStart]; rfl) (by simpa [hStart] using hCap)).1
  exact hr.trans (congrArg (fun z=>projectedInvokes (originalNamedInvokeKey ban) z.1)
    (hSame.trans hClocks).symm)

end
end JSP960.TrueFourCycle

