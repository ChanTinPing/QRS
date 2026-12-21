module

public import TrueFourCycleNativeLateGlobalSweepAlias
public import TrueFourCycleNativeScopedAnnotated
@[expose] public section

/-! Literal compilation of the six physical-selected jobs underlying
a marked effective-brace comparison. The clean no-disagreement case
uses one joint geometry sweep, including all reads from the passive
root's two stages. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

def sixSelectorRoot (j : Fin 6) : Fin 3 := ⟨j.val/2,by omega⟩

def sixSelectorMode (j : Fin 6) : OrdinalPivotSelector :=
  if j.val=0 then .full false else if j.val=1 then .full true else .threshold (decide (j.val%2=0))

def sixSignedScore (z : Fin 6→Bool) : ℝ :=
  (pathBoolWeight (z 0)-pathBoolWeight (z 1))*
  ((pathBoolWeight (z 2)-pathBoolWeight (z 3))*pathBoolWeight (z 4)+
    pathBoolWeight (z 3)*(pathBoolWeight (z 4)-pathBoolWeight (z 5)))

def physicalSelectorOnOffer (phys : OfferType os≃Fin m) (pivot : OfferType os)
    (s : OrdinalPivotSelector) (T : Offer) : Bool :=
  if h : T∈os.toFinset then s.pick phys pivot ⟨T,h⟩ else false

theorem physical_selector_on_own_type (phys : OfferType os≃Fin m) (pivot : OfferType os)
    (s : OrdinalPivotSelector) (T : OfferType os) :
    physicalSelectorOnOffer phys pivot s T.val=s.pick phys pivot T := by
  simp [physicalSelectorOnOffer,T.property]

def sixGroupedPhysicalStages (phys : OfferType os≃Fin m) (pivot : OfferType os)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) :
    List (PhysicalTimedStage (Call Root g os B) Bool) :=
  List.ofFn (fun j : Fin 6=>⟨r (sixSelectorRoot j),t (sixSelectorRoot j),
    physicalSelectorOnOffer phys pivot (sixSelectorMode j)⟩)

set_option maxHeartbeats 3400000 in
theorem actual_six_grouped_brace_disagreement_has_a_real_old_alias_after_clean_sweep
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (x : ScopeKeys g os B ban Bool→ℝ) (pivot : EffectiveScopedBase g os B ban) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed) (hStart : ∀ j,(r j).history.back=[])
    (hCap : q≤B) (hSup : ∀ j,supportedFocus (r j)) :
    let sc := logicalMarkerOf (Root:=Root) seed ban
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys (raw pivot) r t
    let jobs := Js.map (fromScopedStage seed ban x)
    let P := actualPresentation Root g os B hinit
    let old := mixedTrace P q jobs
    let trueBit (j : Fin 6) := (timed (fun o : Address Root g os B=>
      x (sc o,(sixSelectorMode j).pick phys (raw pivot) o.2)) catalog nextCall q
        (r (sixSelectorRoot j)) (t (sixSelectorRoot j))).2
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    extraSnapshot P seed seen old=∅ →
    sixSignedScore trueBit≠activePassiveBrace (num pivot) (f 0) (f 1) (f 2) (ordinalMasterTape num x) →
    ∃ j : Fin 6,∃ c o,
      let trace := (timed (fun o : Address Root g os B=>
        x (sc o,(sixSelectorMode j).pick phys (raw pivot) o.2)) catalog nextCall q
          (r (sixSelectorRoot j)) (t (sixSelectorRoot j))).1
      Action.read c o∈trace ∧ trace⊆old ∧
      Causal nextCall ({r (sixSelectorRoot j)},∅) trace ∧
      o.2=raw pivot ∧ sc o≠pivot := by
  classical
  intro sc raw num Js jobs P old trueBit f hClean hD
  let pick (j : Fin 6) (u : EffectiveScopedBase g os B ban) :=
    x (u,(sixSelectorMode j).pick num pivot u)
  let eff (j : Fin 6) :=
    (timed (pick j∘realRoutedEffectiveKey ban) (realRoutedEffectiveCatalogue ban)
      (realRoutedEffectiveNext ban) q (.inl (r (sixSelectorRoot j))) (t (sixSelectorRoot j))).2
  let Z := ordinalMasterTape num x
  let i := num pivot
  have hf (j : Fin 3) (p : EffectiveScopedBase g os B ban→ℝ) :
      f j (p∘num.symm)=pathBoolWeight ((timed (p∘realRoutedEffectiveKey ban)
        (realRoutedEffectiveCatalogue ban) (realRoutedEffectiveNext ban) q (.inl (r j)) (t j)).2) := by
    simp [f,routedBraceScore,routedBraceBit,Function.comp_def]
  have hg₀ : hybrid Z d=(fun u=>x (u,scopedFullSelector num i false u))∘num.symm :=
    funext (ordinal_telescope_full_original_lane num x i)
  have hg₁ : hybrid (pointSwap i Z) d=(fun u=>x (u,scopedFullSelector num i true u))∘num.symm :=
    funext (ordinal_telescope_full_swapped_lane num x i)
  have hp₀ : hybrid Z (i.val+1)=(fun u=>x (u,scopedPrefixSelector num (i.val+1) u))∘num.symm :=
    funext (ordinal_telescope_prefix_lane num x (i.val+1))
  have hp₁ : hybrid Z i.val=(fun u=>x (u,scopedPrefixSelector num i.val u))∘num.symm :=
    funext (ordinal_telescope_prefix_lane num x i.val)
  have hSc : activePassiveBrace i (f 0) (f 1) (f 2) Z=sixSignedScore eff := by
    unfold activePassiveBrace leftDiff pivotDiff
    rw [hg₀,hg₁,hp₀,hp₁]
    simp only [hf]
    rfl
  have hBad : ∃ j,trueBit j≠eff j := by
    by_contra h
    push_neg at h
    exact hD ((congrArg sixSignedScore (funext h)).trans hSc.symm)
  let job (j : Fin 6) : MixedJob (Address Root g os B) (Call Root g os B) ℝ :=
    ⟨fun o=>x (sc o,(sixSelectorMode j).pick phys (raw pivot) o.2),
      r (sixSelectorRoot j),t (sixSelectorRoot j)⟩
  have hJobs : jobs=List.ofFn job := by
    unfold jobs Js sixGroupedPhysicalStages
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    let J : PhysicalTimedStage (Call Root g os B) Bool :=
      ⟨r (sixSelectorRoot j),t (sixSelectorRoot j),physicalSelectorOnOffer phys (raw pivot) (sixSelectorMode j)⟩
    change fromScopedStage seed ban x J=job j
    have hh : (x∘scopedStageClock seed ban J)=(job j).get := by
      funext o
      change x (predictableScopedReplayClock seed ban o
        (physicalSelectorOnOffer phys (raw pivot) (sixSelectorMode j) o.2.val)) =
          x (sc o,(sixSelectorMode j).pick phys (raw pivot) o.2)
      rw [physical_selector_on_own_type]
      rfl
    unfold fromScopedStage
    rw [hh]
  have hIn (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (h : J∈jobs) :
      J.root∈range r ∧ coversFocus seen (P.data J.root).focus := by
    rw [hJobs] at h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    refine ⟨⟨sixSelectorRoot j,rfl⟩,?_⟩
    intro e he
    have hh : e∈within seen g.toFinset := hAll.symm ▸ hFocus _ he
    exact (Finset.mem_filter.mp hh).2
  have hChron := mixedTrace_chronology P q jobs seen (fun J h=>(hIn J h).2)
  have hCa := mixedTrace_causal P q jobs (range r,∅) (fun J h=>(hIn J h).1)
  obtain ⟨j,hj⟩ := hBad
  let oldj := (timed (job j).get catalog nextCall q (job j).root (job j).cutoff).1
  have hJob : job j∈jobs := by rw [hJobs]; exact List.mem_ofFn.mpr ⟨j,rfl⟩
  have hSub : oldj⊆old := by
    intro a ha
    exact (mixed_job_trace_sublist P q jobs (job j) hJob).subset ha
  obtain ⟨c,o,hRead,hO,hOwn⟩ := a_selector_disagreement_inside_clean_global_sweep_is_a_real_old_owner_read
    hinit seed seen ban hCanon hAll hBan phys localOrd (sixSelectorMode j) x pivot q
    (r (sixSelectorRoot j)) (t (sixSelectorRoot j)) (hFocus _) (hStart _) hCap (hSup _)
    old (range r) hChron hCa (by rintro _ ⟨a,rfl⟩; exact hFocus a) hClean hSub hj
  have hLocal : Causal nextCall ({r (sixSelectorRoot j)},∅) oldj :=
    timed_causal (job j).get catalog nextCall q (job j).root (job j).cutoff
      ({r (sixSelectorRoot j)},∅) (Set.mem_singleton _)
  exact ⟨j,c,o,hRead,hSub,hLocal,hO,hOwn⟩

end
end JSP960.TrueFourCycle
