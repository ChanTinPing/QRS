module

public import TrueFourCycleNativeLateFiberZero
@[expose] public section

/-! Sum the entire logical fiber of the current physical type before
comparing marked contributions. On a completed clean six-phase sweep
there is either no read of that physical type and both sides are
zero, or exactly one owner and its original signed value agrees. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity Set
open scoped List BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

def sixScopedPhysicalJob (seed : Finset Edge) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (T : OfferType os) (r : Fin 3→Call Root g os B)
    (t : Fin 3→ℝ) (x : ScopeKeys g os B ban Bool→ℝ) (j : Fin 6) :
    MixedJob (Address Root g os B) (Call Root g os B) ℝ :=
  ⟨fun a=>x (logicalMarkerOf seed ban a,(sixSelectorMode j).pick phys T a.2),
    r (sixSelectorRoot j),t (sixSelectorRoot j)⟩

theorem six_grouped_jobs_eq_physical_jobs (seed : Finset Edge) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (T : OfferType os) (r : Fin 3→Call Root g os B)
    (t : Fin 3→ℝ) (x : ScopeKeys g os B ban Bool→ℝ) :
    (sixGroupedPhysicalStages phys T r t).map (fromScopedStage seed ban x) =
      List.ofFn (sixScopedPhysicalJob seed ban phys T r t x) := by
  unfold sixGroupedPhysicalStages
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  let J : PhysicalTimedStage (Call Root g os B) Bool :=
    ⟨r (sixSelectorRoot j),t (sixSelectorRoot j),physicalSelectorOnOffer phys T (sixSelectorMode j)⟩
  change fromScopedStage seed ban x J=sixScopedPhysicalJob seed ban phys T r t x j
  have h : (x∘scopedStageClock seed ban J)=(sixScopedPhysicalJob seed ban phys T r t x j).get := by
    funext a
    change x (predictableScopedReplayClock seed ban a
      (physicalSelectorOnOffer phys T (sixSelectorMode j) a.2.val)) =
        x (logicalMarkerOf seed ban a,(sixSelectorMode j).pick phys T a.2)
    rw [physical_selector_on_own_type]
    rfl
  unfold fromScopedStage
  rw [h]
  rfl

set_option maxHeartbeats 8600000 in
theorem actual_clean_single_raw_fiber_signed_collapse
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (T : OfferType os) (q : ℕ) (hLen : 0<B) (hCap : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[] ∧ (r j).parent=none)
    (hSup : ∀ j,supportedFocus (r j))
    (x : ScopeKeys g os B ban Bool→ℝ) :
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys T r t
    let P := actualPresentation Root g os B hinit
    let old := mixedTrace P q (Js.map (fromScopedStage seed ban x))
    let bits (j : Fin 6) := (timed (sixScopedPhysicalJob seed ban phys T r t x j).get catalog
      nextCall q (r (sixSelectorRoot j)) (t (sixSelectorRoot j))).2
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    extraSnapshot P seed seen old=∅ →
    (∑ u ∈ Finset.univ.filter (fun u=>raw u=T),
      activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num x))=sixSignedScore bits := by
  classical
  intro raw num Js P old bits f hClean
  let sc : Address Root g os B→EffectiveScopedBase g os B ban := logicalMarkerOf seed ban
  let job := sixScopedPhysicalJob seed ban phys T r t x
  let J := Js.map (fromScopedStage seed ban x)
  have hJobs : J=List.ofFn job := six_grouped_jobs_eq_physical_jobs seed ban phys T r t x
  have hRO (j : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hj : j∈J) :
      ∃ i : Fin 6,j.root=r (sixSelectorRoot i) := by
    rw [hJobs] at hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact ⟨i,rfl⟩
  have hJR : ∀ j∈J,(physicalCall j.root).focus⊆seed := by
    intro j hj
    obtain ⟨i,hi⟩ := hRO j hj
    rw [hi]
    exact hFocus _
  have hJW : ∀ j∈J,j.root.history.back=[] ∧ j.root.parent=none := by
    intro j hj
    obtain ⟨i,hi⟩ := hRO j hj
    rw [hi]
    exact hStart _
  have hJC : ∀ j∈J,q+j.root.history.back.length≤B := by
    intro j hj
    simpa only [(hJW j hj).1,List.length_nil,Nat.add_zero] using hCap
  have hSeen (j : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hj : j∈J) :
      coversFocus seen (P.data j.root).focus := by
    intro a ha
    have hh : a∈within seen g.toFinset := hAll.symm ▸ hJR j hj ha
    exact (Finset.mem_filter.mp hh).2
  have hC := mixedTrace_chronology P q J seen hSeen
  have hA := mixedTrace_causal P q J (range r,∅) (fun j hj=>by
    obtain ⟨i,hi⟩ := hRO j hj
    exact ⟨sixSelectorRoot i,hi.symm⟩)
  have hRoot : ∀ a∈range r,(physicalCall a).focus⊆seed := by
    rintro _ ⟨i,rfl⟩
    exact hFocus i
  have hJob (i : Fin 6) : job i∈J := by
    rw [hJobs]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have hSub (i : Fin 6) :
      (timed (job i).get catalog nextCall q (r (sixSelectorRoot i)) (t (sixSelectorRoot i))).1⊆old :=
    (mixed_job_trace_sublist P q J (job i) (hJob i)).subset
  have hOwn (c : Call Root g os B) (a : Address Root g os B)
      (b : Call Root g os B) (z : Address Root g os B) (ha : Action.read c a∈old) (hz : Action.read b z∈old)
      (hType : a.2=z.2) : sc a=sc z := by
    let p := predictableScopedReplayClock seed ban a ()
    let w := predictableScopedReplayClock seed ban z ()
    have haCat : a∈catalog c := by
      obtain ⟨pre,post,he⟩ := List.append_of_mem ha
      have hAt : Chronology P seen (pre++Action.read c a::post) := by
        rw [←he]
        exact hC
      exact (Chronology.at_read P hAt).1
    have hzCat : z∈catalog b := by
      obtain ⟨pre,post,he⟩ := List.append_of_mem hz
      have hAt : Chronology P seen (pre++Action.read b z::post) := by
        rw [←he]
        exact hC
      exact (Chronology.at_read P hAt).1
    have hp : isScopedCatalogRead seed ban p (.read c a) :=
      ⟨c,a,haCat,rfl,rfl⟩
    have hw : isScopedCatalogRead seed ban w (.read b z) :=
      ⟨b,z,hzCat,rfl,rfl⟩
    have he : (scopedReplayClockPhysical ban p).1=(scopedReplayClockPhysical ban w).1 := by
      simpa only [p,w,predictableScopedReplayClock_physical] using hType
    exact actual_clean_mixed_history_unique_type_owner_arbitrary_priorities hinit seed seen ban q J
      hLen hJR hJW hJC hCanon hAll hBan List.prefix_rfl hClean p w ha hz hp hw he
  have hBase : (job 0).get=fun a=>x (sc a,false) := by
    funext a
    simp [job,sixScopedPhysicalJob,sixSelectorMode,OrdinalPivotSelector.pick,scopedFullSelector,sc]
  have hBaseSub : (timed (fun a=>x (sc a,false)) catalog nextCall q (r 0) (t 0)).1⊆old := by
    have hh := hSub 0
    rw [hBase] at hh
    exact hh
  have hZero (u : EffectiveScopedBase g os B ban)
      (hUnread : ∀ c o,Action.read c o∈old → sc o≠u) :
      activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num x)=0 := by
    have hL := routed_left_flip_eq_zero_if_not_read_on_clean_genuine_base hinit seed seen ban hCanon
      hAll hBan num x u q (r 0) (t 0) (hFocus 0) (hStart 0).1 hCap (hSup 0)
      old (range r) hC hA hRoot hClean hBaseSub
      (fun c o ho=>hUnread c o (hBaseSub ho))
    unfold activePassiveBrace f
    rw [hL,zero_mul]
  by_cases hHit : ∃ c o,Action.read c o∈old ∧ o.2=T
  · obtain ⟨c,a,ha,haT⟩ := hHit
    let u := sc a
    have hu : raw u=T := (rawMarkerOf_logicalMarkerOf seed ban a).trans haT
    have hS := actual_six_grouped_brace_disagreement_has_a_real_old_alias_after_clean_sweep
      hinit seed seen ban hCanon hAll hBan phys localOrd x u q r t hFocus
      (fun j=>(hStart j).1) hCap hSup
    have hVal : activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num x)=sixSignedScore bits := by
      apply Classical.byContradiction
      intro hne
      simp only [show rawMarkerOf ban u=T from hu] at hS
      obtain ⟨j,b,z,hz,hzSub,_,hzT,hBad⟩ := hS hClean (Ne.symm hne)
      exact hBad ((hOwn b z c a (hzSub hz) ha (hzT.trans haT.symm)))
    rw [Finset.sum_eq_single u]
    · exact hVal
    · intro z hz hzu
      have hzT := (Finset.mem_filter.mp hz).2
      apply hZero z
      intro b y hy he
      have hY : y.2=T := (rawMarkerOf_logicalMarkerOf seed ban y).symm.trans ((congrArg raw he).trans hzT)
      exact hzu (he.symm.trans (hOwn b y c a hy ha (hY.trans haT.symm)))
    · intro h
      exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)).elim
  · have hAllZero : (∑ u ∈ Finset.univ.filter (fun u=>raw u=T),
      activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num x))=0 := by
      apply Finset.sum_eq_zero
      intro u hu
      apply hZero u
      intro c o ho he
      exact hHit ⟨c,o,ho,(rawMarkerOf_logicalMarkerOf seed ban o).symm.trans
        ((congrArg raw he).trans (Finset.mem_filter.mp hu).2)⟩
    have hh : bits 0=bits 1 := by
      apply timed_answer_congr_on_actual_reads
      intro c a ha
      have hn : a.2≠T := fun h=>hHit ⟨c,a,hSub 0 ha,h⟩
      have hn' : phys a.2≠phys T := fun h=>hn (phys.injective h)
      simp [job,sixScopedPhysicalJob,sixSelectorMode,OrdinalPivotSelector.pick,scopedFullSelector,hn',hn]
    rw [hAllZero]
    simp [sixSignedScore,hh]

end
end JSP960.TrueFourCycle
