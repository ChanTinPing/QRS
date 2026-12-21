module

public import TrueFourCycleNativeLateNamedCoverage
public import TrueFourCycleNativeLateActualNamedScope
public import TrueFourCycleNativeLateIndexedAssay
public import TrueFourCycleNativeLateOldNamedDirectionalRoot
public import TrueFourCycleNativeLateOldNamedInverse
@[expose] public section

/-! The actual old named-clock portfolio with positive assays
checked on the literal read record. The unused side of the
open core has not even been eagerly read by any old phase.
This output can serve as the named portion of a mixed fixed
chart likelihood rather than merely as a geometric rectangle. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B L : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

set_option maxHeartbeats 6000000 in
theorem actual_open_cone_named_paid_old_record_retains_phase_and_order
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hLength : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (hD : D≤B) (Js : List (ScopedStage Root g os B Rep)) (mode : Fin Js.length→Option Bool)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hCore : ∀ T∈os,faceEdges T⊆seed → ∃ j,(τ j).val=T)
    (hCore' : ∀ j,faceEdges (τ j).val⊆seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hRoot : ∀ j : Fin Js.length,(physicalCall Js[j.val].root).focus⊆seed ∧ Js[j.val].root.history.back=[])
    (hMode : ∀ j : Fin Js.length,
      (physicalCall Js[j.val].root).focus⊆{coneInitialPort v vs (mode j)})
    (x : ScopeKeys g os B ban Rep→ℝ)
    (hRaw : ∀ j : Fin Js.length,¬RawReach (x∘scopedStageClock seed ban Js[j.val]) catalog nextCall D
      Js[j.val].root Js[j.val].horizon) :
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let U := scopedCatalogueAnswerHistory catalog seed ban D Js
    let G := U.stopAtMarkerGuard guard []
    let oldTrace := (G.run x).1
    let K := (G.queryProgram.run x).1
    ∃ (W old skip : Finset (Fin L)) (pick : old→Fin Js.length) (mark : old→Fin L),
      let oldPins := Finset.univ.image mark
      let fresh := Finset.univ\(W∪skip)
      oldPins⊆W ∧ Disjoint oldPins fresh ∧ oldPins.card=old.card ∧
      (Finset.univ\(oldPins∪fresh)).card≤2*(9*Js.length+2) ∧
      (∀ i : old,∃ c o,
        (o : Address Root g os B).2=τ (mark i) ∧
        (physicalCall c).parent=some (τ i.val).val ∧
        (physicalCall c).focus=coneIncomingCharge v vs ((mode (pick i)).getD false) i.val ∧
        let key := scopedStageClock seed ban Js[(pick i).val]
        let dir := ((mode (pick i)).getD false)
        let fp (T : OfferType os) : ScopeKeys g os B ban Rep := (.inl T,Js[(pick i).val].select T.val)
        key o=fp (τ (mark i)) ∧ decodedOldConeParent dir (mark i)=some i.val ∧
        c.history.back.length<D ∧ key o∈K ∧
        capturedAssayCheck catalog nextCall D c key (key o) oldTrace (K.map (fun z=>(z,x z))) ∧
        (∀ j,routedNamedRank dir j<routedNamedRank dir (mark i)→
          x (fp (τ (mark i)))<x (fp (τ j)))) ∧
      (∀ i j : old,i≠j →
        Disjoint (coneIncomingCharge v vs ((mode (pick i)).getD false) i.val)
          (coneIncomingCharge v vs ((mode (pick j)).getD false) j.val)) ∧
      (∀ i∈fresh,∀ rep : Rep,((Sum.inl (τ i),rep) : ScopeKeys g os B ban Rep)∉K) ∧
      (∀ i∈fresh,∀ b : Bool,∀ a∈coneIncomingCharge v vs b i,
        ∀ T∈os,a∈faceEdges T → ¬faceEdges T⊆seed →
        ∀ c o,Action.read c o∈oldTrace → (o : Address Root g os B).2.val≠T) := by
  classical
  intro P guard U G oldTrace K
  let J := Js.map (fromScopedStage seed ban x)
  let toStage : Fin J.length→Fin Js.length := Fin.cast (List.length_map _)
  let hMode' (j : Fin J.length) := mode (toStage j)
  have hAt (j : Fin J.length) : J[j.val]=fromScopedStage seed ban x Js[(toStage j).val] :=
    List.getElem_map (fromScopedStage seed ban x)
  have hRoots (j : Fin J.length) : (physicalCall J[j.val].root).focus⊆seed := by
    rw [hAt]
    exact (hRoot (toStage j)).1
  have hModes (j : Fin J.length) :
      (physicalCall J[j.val].root).focus⊆{coneInitialPort v vs (hMode' j)} := by
    rw [hAt]
    exact hMode (toStage j)
  have hRaw' (j : Fin J.length) : ¬RawReach J[j.val].get catalog nextCall D
      J[j.val].root J[j.val].cutoff := by
    rw [hAt]
    exact hRaw (toStage j)
  have hPre : oldTrace<+:mixedTrace P D J :=
    true_answer_sweep_stop_is_prefix_of_physical_jobs hinit seed ban D Js guard x
  have hClean0 : extraSnapshot P seed seen []=∅ := by
    simp [P,extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
  have hClean : extraSnapshot P seed seen oldTrace=∅ :=
    U.markerGuard_all_available_prefixes_good (fun ys=>extraSnapshot P seed seen ys=∅)
      x [] hClean0 List.prefix_rfl
  obtain ⟨W,old,skip,pick,mark,hOld,hW,hSkip,hMark,hInj,hPay,hDis,hNamed,hLate⟩ :=
    actual_mixed_stopped_cone_has_distinct_positive_old_assays_and_unread_late_ports hinit v vs hv
      hLength (fun j=>(τ j).val) hτ D J hMode' seen seed hCanon hAll hCore hCore' hRoots hModes hRaw'
      oldTrace hPre hClean
  obtain ⟨hOldW,hDN,hCard,hMiss⟩ := repicked_old_named_and_fresh_cover_the_link W old skip hOld hW
    (fun j=>(τ j).val) mark hMark hInj
  have hLen : J.length=Js.length := List.length_map _
  let fresh := Finset.univ\(W∪skip)
  have hOutside (i : Fin L) (hi : i∈fresh) : i∉W ∧ i∉skip := by
    have h := (Finset.mem_sdiff.mp hi).2
    exact ⟨fun hI=>h (Finset.mem_union_left _ hI),fun hI=>h (Finset.mem_union_right _ hI)⟩
  have hStart (j : Fin J.length) : J[j.val].root.history.back=[] := by
    rw [hAt]
    exact (hRoot (toStage j)).2
  have hSeen (j : Fin J.length) : coversFocus seen (P.data J[j.val].root).focus := by
    intro a ha
    have hA : a∈within seen g.toFinset := hAll.symm ▸ hRoots j ha
    exact (Finset.mem_filter.mp hA).2
  let allRoots := Set.range (fun j : Fin J.length=>J[j.val].root)
  have hAllRoot (c) (hc : c∈allRoots) : (physicalCall c).focus⊆seed := by
    obtain ⟨j,rfl⟩ := hc
    exact hRoots j
  have hJobs (job) (hj : job∈J) : ∃ j : Fin J.length,J[j.val]=job := by
    obtain ⟨j,hj',he⟩ := List.mem_iff_getElem.mp hj
    exact ⟨⟨j,hj'⟩,he⟩
  have hPreCopy := hPre
  obtain ⟨tail,hTail⟩ := hPreCopy
  have hCh := (hTail ▸ mixedTrace_chronology P D J seen (fun job hj=>by
    obtain ⟨j,rfl⟩ := hJobs job hj
    exact hSeen j)).prefix P
  have hCa := (hTail ▸ mixedTrace_causal P D J (allRoots,∅) (fun job hj=>by
    obtain ⟨j,rfl⟩ := hJobs job hj
    exact ⟨j,rfl⟩)).prefix
  have hBlock := actual_mixed_prefix_cut_blocks P D J hPre seen hSeen
  have hDepthAll := actual_old_prefix_and_declared_markers_have_local_bounds
    hinit seed seen D J (fun job hJ=>by obtain ⟨j,rfl⟩:=hJobs job hJ; exact hSeen j)
    (fun job hJ=>by obtain ⟨j,rfl⟩:=hJobs job hJ; exact ⟨hRoots j,hStart j⟩)
    oldTrace hPre []
  simp only [List.flatMap_nil,List.append_nil] at hDepthAll
  refine ⟨W,old,skip,toStage∘pick,mark,hOldW,hDN,hCard,hMiss.trans ?_,?_,hDis,?_,?_⟩
  · rw [←hLen]
    exact Nat.mul_le_mul_left _ hSkip
  · intro i
    obtain ⟨c,o,hO,hPar,hFocus,hInv,_,_⟩ := hPay i
    let j := pick i
    let part := cutMixedJobBlocks P D J oldTrace.length j
    let job := J[j.val]
    let stage := Js[(toStage j).val]
    let dir := (mode (toStage j)).getD false
    have hParts : part⊆oldTrace := fun a ha=>(hBlock.1 a).mpr ⟨j,ha⟩
    have hInv' : Action.invoke c o∈part := hInv
    have hCat := ((hBlock.2.2.1 j).invoked_face_known P hInv').1
    have hO' : o.2=τ (mark i) := Subtype.ext hO
    have hNamed : faceEdges o.2.val⊆seed := hO ▸ hCore' (mark i)
    have hR := local_named_invocation_stays_on_the_actual_preplanted_core hinit seed seen
      allRoots job.root oldTrace part hParts hCh hCa (hBlock.2.2.2 j) hCanon hAll
      hAllRoot hClean c o hInv' hNamed
    obtain ⟨dir',hDir,hDirection⟩ := actual_named_payment_uses_a_directional_root P seed seen v vs hv
      hLength (fun j=>(τ j).val) hτ hCore job.root (mode (toStage j)) (hModes j)
      part (hBlock.2.2.1 j) c o hR hInv' hNamed
    have hDir' : dir=dir' := by simp [dir,hDir]
    have hGone : (τ (mark i)).val∈ban := (hBan _ (List.mem_toFinset.mp (τ _).property)).mpr (hCore' _)
    have hDecode := actual_old_named_paid_pin_has_exact_decoded_parent_and_clock hinit v vs hv τ hτ
      seed ban dir i.val (mark i) stage c o hCat hO' hPar hFocus hGone
    obtain ⟨hRead,hAssay⟩ := indexed_actual_cut_row_has_read_only_positive_assay hinit seed ban D x Js
      guard (toStage j) c o (hRaw _) hInv'
    have hDepth (c' o') (ha : Action.invoke c' o'∈part) : c'.history.back.length<B :=
      ((hDepthAll oldTrace List.prefix_rfl c' o' (hParts ha)).2).trans_le hD
    let prio (T : OfferType os) := x (.inl T,stage.select T.val)
    have hGet (o : Address Root g os B) (ho : ∃ k,τ k=o.2) : job.get o=prio o.2 := by
      obtain ⟨k,hk⟩ := ho
      have hN : o.2.val∈ban := (hBan _ (List.mem_toFinset.mp o.2.property)).mpr
        ((congrArg Subtype.val hk) ▸ hCore' k)
      change J[j.val].get o=prio o.2
      rw [hAt]
      change x (predictableScopedReplayClock seed ban o (stage.select o.2.val))=prio o.2
      unfold predictableScopedReplayClock prio
      rw [dif_pos hN]
    have hRank := paid_named_invocation_dominates_later_clock_in_its_actual_old_phase
      hinit v vs hv τ hτ seed seen dir' job.root hDirection (hStart j) part
      (hBlock.2.2.1 j) hCore hDepth c o (mark i) hInv' hO' hR job.get prio hGet D job.cutoff hD
      (hBlock.2.1 j).subset
    refine ⟨c,o,hO',hPar,hFocus,hDecode.2,hDecode.1,
      (hDepthAll oldTrace List.prefix_rfl c o (hParts hInv')).2,hRead,hAssay,?_⟩
    intro k hk
    apply hRank k
    exact hDir' ▸ hk
  · intro i hi
    exact true_answer_sweep_unread_named_type_if_not_a_physical_read seed ban D Js guard x
      (τ i) (hNamed i (hOutside i hi).1 (hOutside i hi).2)
  · intro i hi
    exact hLate i (hOutside i hi).1 (hOutside i hi).2

end
end JSP960.TrueFourCycle
