module

public import TrueFourCycleNativeOpenNamedCoverReplay
public import TrueFourCycleNativeLateFiberCollapse
@[expose] public section

/-! Discharge the real-stage replay for all six fixed selectors on
their common clean ledger. If the pivot is read there, cleanliness
selects a single actual owner throughout that ledger. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

set_option maxHeartbeats 18000000 in
theorem clean_six_actual_owner_replays_all_named_invocations
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (u : EffectiveScopedBase g os B ban) (q : ℕ) (hLen : 0<B) (hCap : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[] ∧ (r j).parent=none)
    (hSup : ∀ j,supportedFocus (r j)) (x : ScopeKeys g os B ban Bool→ℝ) :
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let sc := logicalMarkerOf (Root:=Root) seed ban
    let Js := sixGroupedPhysicalStages phys (raw u) r t
    let P := actualPresentation Root g os B hinit
    let J := Js.map (fromScopedStage seed ban x)
    let old := mixedTrace P q J
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    extraSnapshot P seed seen old=∅ →
    (∃ c a,Action.read c a∈old ∧ sc a=u) →
    ∀ (j : Fin 6) (U : OfferType os),
       let s := (sixSelectorMode j).pick num u
       U∈projectedInvokes (routedNamedInvokeKey ban)
         (timed (masterScoreSelector x s∘key) cat next q (.inl (r (sixSelectorRoot j))) (t (sixSelectorRoot j))).1 →
       ∃ c a,Action.invoke c a∈old ∧ a.2=U := by
  classical
  intro raw num sc Js P J old key cat next hClean hRead j U s hU
  let job := sixScopedPhysicalJob seed ban phys (raw u) r t x
  have hJ : J=List.ofFn job := six_grouped_jobs_eq_physical_jobs seed ban phys (raw u) r t x
  have hRootIndex (Y : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hY : Y∈J) :
      ∃ a : Fin 6,Y.root=r (sixSelectorRoot a) := by
    rw [hJ] at hY
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hY
    exact ⟨a,rfl⟩
  have hYR : ∀ Y∈J,(physicalCall Y.root).focus⊆seed := by
    intro Y hY
    obtain ⟨a,ha⟩ := hRootIndex Y hY
    rw [ha]
    exact hFocus _
  have hYW : ∀ Y∈J,Y.root.history.back=[] ∧ Y.root.parent=none := by
    intro Y hY
    obtain ⟨a,ha⟩ := hRootIndex Y hY
    rw [ha]
    exact hStart _
  have hYC : ∀ Y∈J,q+Y.root.history.back.length≤B := by
    intro Y hY
    simpa only [(hYW Y hY).1,List.length_nil,Nat.add_zero] using hCap
  have hSeen (Y : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hY : Y∈J) :
      coversFocus seen (P.data Y.root).focus := by
    intro a ha
    have hM : a∈within seen g.toFinset := hAll.symm ▸ hYR Y hY ha
    exact (Finset.mem_filter.mp hM).2
  have hCh := mixedTrace_chronology P q J seen hSeen
  have hCa := mixedTrace_causal P q J (range r,∅) (fun Y hY=>by
    obtain ⟨a,ha⟩ := hRootIndex Y hY
    exact ⟨sixSelectorRoot a,ha.symm⟩)
  have hRoot : ∀ a∈range r,(physicalCall a).focus⊆seed := by
    rintro _ ⟨i,rfl⟩
    exact hFocus i
  obtain ⟨c',a',ha',hOwn'⟩ := hRead
  have hOwner : ∀ c a,Action.read c a∈old→a.2=raw u→sc a=u := by
    intro c a ha hA
    let p := predictableScopedReplayClock seed ban a ()
    let w := predictableScopedReplayClock seed ban a' ()
    have haCat : a∈catalog c := by
      obtain ⟨pre,post,he⟩ := List.append_of_mem ha
      have hAt : Chronology P seen (pre++Action.read c a::post) := by rw [←he]; exact hCh
      exact (Chronology.at_read P hAt).1
    have haCat' : a'∈catalog c' := by
      obtain ⟨pre,post,he⟩ := List.append_of_mem ha'
      have hAt : Chronology P seen (pre++Action.read c' a'::post) := by rw [←he]; exact hCh
      exact (Chronology.at_read P hAt).1
    have hp : isScopedCatalogRead seed ban p (.read c a) := ⟨c,a,haCat,rfl,rfl⟩
    have hw : isScopedCatalogRead seed ban w (.read c' a') := ⟨c',a',haCat',rfl,rfl⟩
    have he : (scopedReplayClockPhysical ban p).1=(scopedReplayClockPhysical ban w).1 := by
      simp only [p,w,predictableScopedReplayClock_physical]
      exact hA.trans ((rawMarkerOf_logicalMarkerOf seed ban a').symm.trans (congrArg raw hOwn')).symm
    exact (actual_clean_mixed_history_unique_type_owner_arbitrary_priorities hinit seed seen ban q J
      hLen hYR hYW hYC hCanon hAll hBan List.prefix_rfl hClean p w ha ha' hp hw he).trans hOwn'
  have hJob : job j∈J := by rw [hJ]; exact List.mem_ofFn.mpr ⟨j,rfl⟩
  have hSub : (timed (job j).get catalog nextCall q (job j).root (job j).cutoff).1⊆old :=
    (mixed_job_trace_sublist P q J (job j) hJob).subset
  have hA := clean_raw_owner_stage_same_named_invocations hinit seed seen ban hCanon hAll hBan phys localOrd
    (sixSelectorMode j) x u q (r (sixSelectorRoot j)) (t (sixSelectorRoot j))
    (hFocus _) (hStart _).1 hCap (hSup _) old (range r) hCh hCa hRoot hClean hSub hOwner
  have hU' : U∈projectedInvokes (originalNamedInvokeKey ban)
      (timed (job j).get catalog nextCall q (job j).root (job j).cutoff).1 := hA ▸ hU
  obtain ⟨c,a,ha,he⟩ := (mem_projectedInvokes_iff _ _ _).mp hU'
  have hKey : a.2=U := by
    by_cases hM : a.2.val∈ban
    · simpa [originalNamedInvokeKey,hM] using he
    · simp [originalNamedInvokeKey,hM] at he
  exact ⟨c,a,hSub ha,hKey⟩

end
end JSP960.TrueFourCycle

