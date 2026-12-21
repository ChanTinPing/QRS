module

public import TrueFourCycleNativeLateSelectorActualRead
public import TrueFourCycleNativeCleanStopProof
public import TrueFourCycleNativeGuardedTimedCatalog
@[expose] public section

/-! For a clean physical-selected stage, changing to the actual
logical catalogue does not change the complete annotated trace
or its Boolean. Consequently any residual repivot-selector
disagreement is a literal old read of the same raw pivot through
a different owner. The geometric failure case stays separate. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open AnnotatedProgram Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem timed_congr_on_actual_entered_catalogues {C O : Type*}
    (p q : C→List O) (next : O→C) (get : O→ℝ) (k : ℕ) (c : C) (t : ℝ)
    (h : p c=q c) (hLocal : ∀ d o,Action.invoke d o∈(timed get p next k c t).1→p (next o)=q (next o)) :
    timed get p next k c t=timed get q next k c t := by
  let guard : List (Action C O)→Action C O→Bool := fun _ _=>false
  have complete (cat : C→List O) :
      ((annotatedTimed cat next k c t).stopAtMarkerGuard guard []).run get =
        ((timed get cat next k c t).1,Sum.inl (timed get cat next k c t).2) := by
    simpa only [annotatedTimed_runs] using
      marker_guard_completes_on_safe_trace guard get [] (annotatedTimed cat next k c t)
        (fun _ _ _=>rfl)
  have hEq := guardedTimed_congr_at_entered_callers p q next get guard k c t [] h (by
    intro d o ho
    exact hLocal d o (by rwa [complete p] at ho))
  rw [complete p,complete q] at hEq
  apply Prod.ext
  · exact congrArg (fun z : List (Action C O)×(Bool⊕Action C O)=>z.1) hEq
  · exact Sum.inl.inj (congrArg (fun z : List (Action C O)×(Bool⊕Action C O)=>z.2) hEq)

variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

set_option maxHeartbeats 4500000 in
theorem genuine_physical_stage_routed_discrepancy_is_extra_or_real_other_owner
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (s : OrdinalPivotSelector) (x : ScopeKeys g os B ban Bool→ℝ)
    (pivot : EffectiveScopedBase g os B ban) (q : ℕ)
    (a : Call Root g os B) (t : ℝ)
    (hFocus : (physicalCall a).focus⊆seed) (hStart : a.history.back=[])
    (hCap : q≤B) (hSup : supportedFocus a) :
    let scope := logicalMarkerOf (Root:=Root) seed ban
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let p : Address Root g os B→ℝ := fun o=>x (scope o,s.pick phys (raw pivot) o.2)
    let E : EffectiveScopedBase g os B ban→ℝ :=
      fun u=>x (u,s.pick (groupedClockOrdinal raw phys localOrd) pivot u)
    let P := actualPresentation Root g os B hinit
    let old := (timed p catalog nextCall q a t).1
    Chronology P seen old →
    ((timed p catalog nextCall q a t).2 ≠
      (timed (E∘realRoutedEffectiveKey ban) (realRoutedEffectiveCatalogue ban)
        (realRoutedEffectiveNext ban) q (.inl a) t).2) →
    extraSnapshot P seed seen old≠∅ ∨
      ∃ c o,Action.read c o∈old ∧ o.2=raw pivot ∧ scope o≠pivot := by
  classical
  intro scope raw p E P old hChron hDiff
  by_cases hExtra : extraSnapshot P seed seen old≠∅
  · exact .inl hExtra
  have hClean : extraSnapshot P seed seen old=∅ := not_not.mp hExtra
  have hCa : Causal nextCall ({a},∅) old :=
    timed_causal p catalog nextCall q a t ({a},∅) (Set.mem_singleton _)
  have hR (c : Call Root g os B) (hc : c∈({a}:Set (Call Root g os B))) :
      (physicalCall c).focus⊆seed := (Set.mem_singleton_iff.mp hc).symm ▸ hFocus
  have hCat (c : Call Root g os B) (o : Address Root g os B) (ho : Action.invoke c o∈old) :
      catalog (nextCall o)=logicalEffectiveCatalog ban (nextCall o) :=
    (actual_clean_invocation_installs_equal_effective_catalog hinit hChron hCa hCanon hAll hR
      ban hBan hClean ho).symm
  have hSame := timed_congr_on_actual_entered_catalogues catalog (logicalEffectiveCatalog ban)
    nextCall p q a t (logical_effective_catalog_initial_eq ban a hStart).symm hCat
  have hRouted := routed_effective_bits_equal_original_on_induced_core hinit seed seen ban hAll hBan
    E q a t hSup hFocus (by rw [hStart]; rfl) (by simpa [hStart] using hCap)
  have hRaw (o : Address Root g os B) : raw (scope o)=o.2 := rawMarkerOf_logicalMarkerOf seed ban o
  have hPhys : (fun o=>x (scope o,s.pick phys (raw pivot) (raw (scope o))))=p := by
    funext o
    change x (scope o,s.pick phys (raw pivot) (raw (scope o)))=
      x (scope o,s.pick phys (raw pivot) o.2)
    rw [hRaw]
  have hDiff' : (timed p (logicalEffectiveCatalog ban) nextCall q a t).2 ≠
      (timed (E∘scope) (logicalEffectiveCatalog ban) nextCall q a t).2 := by
    intro hh
    exact hDiff ((congrArg Prod.snd hSame).trans (hh.trans hRouted))
  obtain ⟨o,ho,hAlias,hDifferent⟩ := physical_selector_scanner_flip_has_genuine_other_owner_read
    raw phys localOrd s scope (logicalEffectiveCatalog ban) nextCall x pivot q a t (hPhys.symm ▸ hDiff')
  rw [hPhys,←hSame] at ho
  obtain ⟨c,hCo⟩ := mem_reads_iff.mp ho
  exact .inr ⟨c,o,hCo,(hRaw o).symm.trans hAlias,hDifferent⟩

end
end JSP960.TrueFourCycle
