module

public import TrueFourCycleNativeLateExteriorCaptureBirthLog
public import TrueFourCycleNativeLateActualDeepFullReplica
@[expose] public section

/-! The actual exterior failure has one decoded finite spread
chart and one private word on the original master tape. The
physical pivot is recovered only after this word is completed.
This is the geometry/entropy admission, separately from the
old and fresh clock likelihood charges. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity AnnotatedProgram Set
open JSP960.BookSingleSurvival.CompetitionCones
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B n m d : ℕ}

set_option maxHeartbeats 9000000 in
theorem actual_marked_exterior_rejection_has_one_fixed_old_and_fresh_chart
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban offers : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hPos : 0<seed.card) (a : ℕ) (hSparse : ∀ V,(within V seed).card≤a*V.card)
    (hInitial : seen.card≤2*seed.card)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (q : ℕ) (hCap : q+q≤B) (D : ℕ)
    (hRows : ∀ e',((physicalCatalog g (trimOffers os ban).toFinset
      (fun T hT=>hinit T ((mem_trim_iff os ban T).mp (List.mem_toFinset.mp hT)).1)).offers e').card≤D)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[])
    (hSup : ∀ j,supportedFocus (r j)) (x : ScopeKeys g os B ban Bool→ℝ) :
    let u : EffectiveScopedBase g os B ban := .inr (e,p)
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys (raw u) r t
    let J := Js.map (fromScopedStage seed ban x)
    let P := actualPresentation Root g os B hinit
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let V := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard (sequenceGuard good) []
    let old := (V.run x).1
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    let ch := masterScoreSelector x
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    ∀ mark, (V.run x).2=.inr mark →
    (∀ j : Fin J.length,¬RawReach J[j.val].get catalog nextCall q J[j.val].root J[j.val].cutoff) →
    (∀ j s,¬RawReach (ch s∘key) cat next q (.inl (r j)) (t j)) →
    activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num x)≠0 →
    ∃ (l : ℕ) (z : Option Edge) (b : ℕ)
      (code : CappedShapeCode n seed.card b 0 1 (2*a+15+z.toList.length))
      (F : LabelledPlane PhysicalShapeNode) (marks X : Finset Edge),
      let w := addressGateWord p
      let v := w.take (l-1)
      let k := w.length-v.length
      let S := exteriorChartWordSet (g:=g) (os:=os) (B:=B) seed ban F.visibleBirthList.toFinset marks z e k
      l≤w.length ∧ e.val∈seed ∧ z.toList.toFinset⊆marks ∧ z.isSome=decide (1<l) ∧
      b≤(2*a+15+z.toList.length)*(q+1) ∧ decodeCappedShape seed seen code=some (F,marks,X) ∧
      X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset ∧
      decodedExteriorOldPrefix seed ban F.visibleBirthList.toFinset marks z=some v ∧ S.card≤(3*D)^k ∧
      (∃ Y∈S,v++Y=w ∧ exteriorChartMark seed ban F.visibleBirthList.toFinset marks z e Y=some u) ∧
      (∃ H₀ : Chronology P seen old,
        let S₀ : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
        let Hhost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
          fun f hf=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
        let B₀ := H₀.birthLog P Hhost hCanon S₀
        F.visibleBirthList.toFinset=retainedPhysicalBirthRows B₀ marks ∧
          b=(B₀.retainedBirths marks).card ∧ marks⊆B₀.ordinary ∧
          marks.card≤2*a+15+z.toList.length ∧ B₀.extra=∅) ∧
      (let U := lateDecodedSeen seen F
       let core := F.decodedScaffold seed ∅
       within U g.toFinset=core ∧ seed⊆core ∧ Chronology P U old ∧ extraSnapshot P core U old=∅) ∧
      ∃ (j : Fin 3) (Z₀ : ScopedActiveRoute ban x u q (r 0) (t 0))
        (Z₁ : ScopedActiveRoute ban x u q (r j) (t j)),
        let W := routedPrivateMembers ban Z₀.path
        j≠0 ∧ (∀ v,v≠u→Z₀.sx v=false) ∧ W.length=w.length ∧
        W=routedPrivateMembers ban Z₁.path ∧
        (∀ v∈(V.queryProgram.run x).1,v∈outsideSelectedPrivateCones ban (latePrivateEntrance e p l)) ∧
        (∀ i : Fin W.length,l < i.val → W[i.val].2 ≠ p →
          let y := W[i.val].2
          let c := attachCallTag e (nextCall y)
          let v := w.take (l+1)
          (e,v)∈latePrivateEntrance e p l ∧
          v<+:word (attachAddressTag e y) ∧ v<+:callStem c ∧
          c.history.back.length+q≤B ∧ callStem c<+:w ∧
          privateRowPass (retainedSideCatalog {w} c) q (x (.inr (e,y),Z₀.sx (.inr (e,y))))
            (fun v=>x (taggedAttachmentScopeEmbedding ban
              (v,Z₀.sx (.inr (v.1.root,unitAddressOfTagged v)))))) := by
  classical
  intro u raw num Js J P good V old f ch cat next key mark hFail hRaw hRouted hNon
  have hQ : q≤B := by omega
  have hArm := actual_six_failed_brace_has_full_left_replica_deep_bank hinit seed seen ban hAll
    phys localOrd e p q hCap r t hFocus hStart hSup x ⟨mark,hFail⟩ hRaw hRouted hNon
  obtain ⟨l,j,Z₀,Z₁,hj,hFull,hL,hW,hSame,hRead,hUn,hPay⟩ := hArm
  let U := scopedCatalogueAnswerHistory catalog seed ban q Js
  let J' := Js.map (fromScopedStage seed ban x)
  have hJobs : J'=List.ofFn (sixScopedPhysicalJob seed ban phys (raw u) r t x) :=
    six_grouped_jobs_eq_physical_jobs seed ban phys (raw u) r t x
  let roots := range r
  have hAt (j : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hj : j∈J') :
      j.root∈roots ∧ (physicalCall j.root).focus⊆seed ∧ j.root.history.back=[] := by
    rw [hJobs] at hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact ⟨⟨sixSelectorRoot i,rfl⟩,hFocus _,hStart _⟩
  have hRoots : ∀ j∈roots,(physicalCall j).focus⊆seed := by
    rintro _ ⟨i,rfl⟩
    exact hFocus i
  have hSeen : ∀ j∈J',coversFocus seen (P.data j.root).focus := by
    intro j hj₀ e he
    have hh : e∈within seen g.toFinset := hAll.symm ▸ (hAt j hj₀).2.1 he
    exact (Finset.mem_filter.mp hh).2
  have hWord : ∀ j∈J',(physicalCall j.root).focus⊆seed ∧ j.root.history.back=[] :=
    fun j hj₀=>(hAt j hj₀).2
  have hLog : (U.run x).1=mixedTrace P q J' := by
    change (U.run x).1=mixedTrace (actualPresentation Root g os B hinit) q
      (Js.map (fromScopedStage seed ban x))
    unfold U
    rw [←scopedTimedHistory_run_is_actual_mixed hinit seed ban q Js x,
      ←scopedCatalogueHistory_native seed ban q Js,←scoped_catalogue_answer_history_erase catalog seed ban q Js,
      mapOutcome_run]
  obtain ⟨hPref,hG⟩ := marker_guard_comes_from_actual_prefix (sequenceGuard good) x [] U mark hFail
  change old++[mark]<+:(U.run x).1 at hPref
  rw [hLog] at hPref
  have hDirty : extraSnapshot P seed seen (old++[mark])≠∅ := by
    simpa only [good,sequenceGuard,List.nil_append,decide_eq_true_eq] using hG
  have hEmpty0 : good [] := by
    simp [good,P,extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
  have hCle : extraSnapshot P seed seen old=∅ :=
    U.markerGuard_all_available_prefixes_good good x [] hEmpty0 List.prefix_rfl
  have hCh₀ := mixedTrace_chronology P q J' seen hSeen
  have hCa₀ := mixedTrace_causal P q J' (roots,∅) (fun j hj₀=>(hAt j hj₀).1)
  obtain ⟨later,hLater⟩ := hPref
  have hCh : Chronology P seen (old++[mark]) := (hLater ▸ hCh₀).prefix P
  have hCa : Causal nextCall (roots,∅) old :=
    ((hLater ▸ hCa₀).prefix (ys:=later)).prefix (ys:=[mark])
  let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  let S : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
  have hHere : old<+:(old++[mark]) := ⟨[mark],rfl⟩
  have hDepth : ∀ (h : Chronology P seen old) (R : Finset Edge),
      ((h.birthLog P hHost hCanon S).asResourceForest.retain R).card≤R.card*(q+1) := by
    intro h R
    have hBounds := actual_old_prefix_and_declared_markers_have_local_bounds hinit seed seen q J'
      hSeen hWord (old++[mark]) ⟨later,hLater⟩ []
    simp only [List.flatMap_nil,List.append_nil] at hBounds
    have hB (c : Call Root g os B) (o : Address Root g os B) (hc : Action.invoke c o∈old) :=
      hBounds old hHere c o hc
    exact actual_clean_static_ancestry_depth_from_calls hinit seed seen ban old roots h hCa hCanon hAll
      hRoots hBan hCle (fun c o hc=>(hB c o hc).2) (fun c o hc=>(hB c o hc).1)
      (fun c o hc=>(hB c o hc).2.trans_le hQ) R
  obtain ⟨z,b,code,F,marks,X,hZ,hSome,hB,hDec,hX,hSub,hOldWord,hRowsOld,hNew⟩ :=
    actual_stopped_exterior_capture_exact_old_frontier_with_birthlog hinit seed seen ban q hQ J' hSeen hWord
      old (hHere.trans ⟨later,hLater⟩) mark hCh hCanon hN hAll hPos hBan offers a hSparse hInitial
      e (addressGateWord p) l hL hRead hCle hDirty hDepth
  obtain ⟨hE,hCount,hSuffix⟩ := stopped_exterior_chart_counts_one_suffix_and_recovers_actual_pivot
    hinit seed ban (fun T hT hh=>(hBan T hT).mp hh) F.visibleBirthList.toFinset marks z
    q hQ (r 0) (hFocus 0) (hSup 0) (t 0) _ _ e p Z₀.path Z₀.route D hRows _
    hOldWord (List.take_prefix ..)
  exact ⟨l,z,b,code,F,marks,X,hL,hE,hZ,hSome,hB,hDec,hX,hSub,hOldWord,hCount,
    hSuffix,hRowsOld,hNew,j,Z₀,Z₁,hj,hFull,hW,hSame,hUn,hPay⟩

end
end JSP960.TrueFourCycle
