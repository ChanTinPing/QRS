module

public import TrueFourCyclePreplantedStoppedNative
public import TrueFourCycleMixedPairReplay
public import TrueFourCycleMixedEnabledReads
@[expose] public section

/-! Replay the selected capped old-forest pairs on their genuine
source jobs, with one common physical disjointness certificate, retaining executable
internal core offers without treating them as private off-core types.
This proof keeps the stopped chronology, not the full later graph. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

private theorem get_eq_of_job_split {X : Type*} {zs l r : List X} {a : X}
    (h : zs = l++a::r) (i : Fin zs.length) (hi : i.val = l.length) : zs.get i = a := by
  have hg : zs[i.val]? = some a := by
    rw [hi,h,List.getElem?_append_right le_rfl]
    simp
  rw [List.getElem?_eq_getElem i.isLt] at hg
  exact Option.some.inj hg

set_option maxHeartbeats 2200000 in
theorem canonical_preplanted_stopped_mixed_decoded_pairs
    {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T)
    (k : ℕ) (seen : Finset ℕ) (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (roots : Set (Call Root g os B)) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hSeen : ∀ J ∈ Js, coversFocus seen (physicalCall J.root).focus)
    (prio : MixedJob (Address Root g os B) (Call Root g os B) ℝ → Offer → ℝ)
    (hPrio : ∀ J ∈ Js, J.get = fun o => prio J o.2.val)
    (hInject : ∀ J ∈ Js, Function.Injective (fun o : OfferType os => prio J o.val))
    (hDepth : ∀ J ∈ Js, k + J.root.history.back.length ≤ B+1)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset)
    (hKinds : ∀ T ∈ os, enabled seed T = true ∨ faceEdges T⊆seed)
    (hRoots : ∀ c ∈ roots, (physicalCall c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (hCap : ∀ J ∈ Js, ¬ rawOfferWalkWithin offers (prio J) k)
    (extraMarks : Finset Edge)
    (xs : List (Action (Call Root g os B) (Address Root g os B)))
    (hPrefix : xs <+: mixedTrace (actualPresentation Root g os B hinit) k Js) :
    let P := actualPresentation Root g os B hinit
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let H : Chronology P seen xs := by
      obtain ⟨r,hr⟩ := hPrefix
      exact Chronology.prefix P (hr.symm ▸ mixedTrace_chronology P k Js seen hSeen)
    let L := H.birthLog P hHost hCanon hSeed
    let ty := actualBirthType hinit seen xs
    let M := L.repairMarks offers ∪ extraMarks
    ∀ (F : LabelledPlane (Edge ⊕ Fin (firstIntroductions seen (timelineVisits P xs)).length)),
      (∀ x p, (x,p) ∈ F.entries none ↔
        x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p) →
      let G := F.mapNodes L.visibleShapeNode
      let J := selectedPairedShapeRequests G seed M
      ∃ job : J → Fin Js.length,
        (∀ q, ∃ i, selectedPairOffer q = ty i ∧
          (job q).val = mixedBirthJobTag P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix i)) ∧
        certifiedFiber (J := J) (Addr := fun _ =>
          Address Unit g (trimOffers os G.shapeBan) B)
        (fun q (_ : Unit) =>
          (shapeReplayScanner G B k (shapeRequestTime (prio (Js.get (job q))) 1 q.val) q.val).run
            (fun o => prio (Js.get (job q)) o.2.val))
        (fun p => p.2.2.val) () ∧
        (∀ q a,a∈((shapeReplayScanner (g:=g) (os:=os) G B k
          (shapeRequestTime (prio (Js.get (job q))) 1 q.val) q.val).run
             (fun o => prio (Js.get (job q)) o.2.val)).1 → enabled seed a.2.val=true) := by
  classical
  intro P hHost H L ty M F hF G J
  have hTy := canonical_actual_birth_verts hinit hHost H hCanon hSeed
  have hOrient := canonical_birthLog_ordered hinit hHost H hCanon hSeed
  have hBan : G.shapeBan = L.retainedBirthTypes M ty := L.shapeBan_eq M F hF hOrient ty hTy
  have one (q : J) : ∃ a : Fin Js.length, ∃ ev : AssayEvidence P L offers M xs,
      ev.block.Nodup ∧ ev.port.focus = shapeRequestFocus q.val ∧
      (∃ T ∈ G.shapeBan, (physicalCall ev.root).parent = some T) ∧
      ev.block = (timed (fun o => prio (Js.get a) o.2.val) catalog nextCall k ev.root
        (shapeRequestTime (prio (Js.get a)) 1 q.val)).1 ∧
      (∀ c o, Action.invoke c o ∈ ev.block → o.2.val ∉ G.shapeBan) ∧
      (timed (fun o => prio (Js.get a) o.2.val) catalog nextCall k ev.root
        (shapeRequestTime (prio (Js.get a)) 1 q.val)).2 = true ∧
      (∀ d p,Action.read d p∈ev.block → enabled seed p.2.val=true) ∧
      ∃ i, selectedPairOffer q = ty i ∧ a.val = mixedBirthJobTag P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix i) := by
    obtain ⟨q,hq,s,d,he⟩ := q
    subst q
    have hP : G.visiblePairCut M s d := by
      exact (show (s ∈ G.visibleBirthList ∧ d ∈ G.visibleBirthList) ∧ G.visiblePairCut M s d by
        simpa [LabelledPlane.shapeRequests] using hq).2
    obtain ⟨i,j,b,e,hSrc,hDst,hTw,hL⟩ := L.pair_request_actual M F hF hOrient s d hP
    subst s d
    obtain ⟨src,hSrc,⟨pre,post,hSplit,hTag⟩,c,hPar,hPass,hSafe,ev,_,hBsub,hRoot,hBlock,hFocus,hFresh⟩ :=
      canonical_preplanted_stopped_native_pair_evidence hinit k seen Js roots hRootSet hSeen prio hPrio
        hCanon seed hSeed hKinds hRoots offers hOffer hCap extraMarks xs hPrefix hDepth i j b e hL hTw
    let a : Fin Js.length := ⟨pre.length,by rw [hSplit]; simp⟩
    have hGet : Js.get a = src := get_eq_of_job_split hSplit a rfl
    have hTime :
        shapeRequestTime (prio src) 1 (.inr ((L.label j,L.pivot j),(L.label i,L.pivot i))) =
          prio src (ty i) := by
      change prio src (shapeBirthOffer (L.label i,L.pivot i)) = _
      rw [L.shapeBorn_offer_eq ty hTy hOrient i]
    have hParBan : ty j ∈ G.shapeBan := by
      rw [hBan]
      have hj := ((L.asResourceForest.mem_chainNodes_iff M _).mp hL.1).1
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,hj⟩,rfl⟩
    have hJobNd' := timed_canonical_book_nodup src.get k src.cutoff [src.root]
      (by simp) (fun c₀ hc => by
        obtain rfl := List.mem_singleton.mp hc
        exact hDepth src hSrc)
    have hJobNd : (mixedJobTrace P k src).Nodup := by
      change (timed src.get catalog nextCall k src.root src.cutoff).1.Nodup
      cases hYes : (timed src.get catalog nextCall k src.root src.cutoff).2 <;>
        simp [timedBook, hYes] at hJobNd' <;> exact hJobNd'
    refine ⟨a,ev,hBsub.nodup hJobNd,?_,⟨ty j,hParBan,hRoot.symm ▸ hPar⟩,?_,?_,?_⟩
    · simpa only [shapeRequestFocus,L.canonical_spoke_recovery j false (hOrient j),
        L.canonical_spoke_recovery j true (hOrient j)] using hFocus
    · rw [hGet,hTime,hRoot,← hPrio src hSrc]
      exact hBlock
    · intro v o ho
      rw [hBan]
      exact hSafe v o (hBlock ▸ ho)
    · refine ⟨?_,?_,i,?_,hTag.symm⟩
      · rw [hGet,hTime,hRoot,← hPrio src hSrc]
        exact hPass
      · intro d p hd
        have hCat := (H.read_focus_known_at_end P (ev.inFull hd)).1
        have hT := (P.sound d p hCat).1
        obtain ⟨f,hf,hfT⟩ := (P.sound d p hCat).2.2
        exact (hKinds _ hT).resolve_right (fun hOld => hFresh d p hd f hf (hOld (mem_faceEdges.mpr hfT)))
      · exact L.shapeBorn_offer_eq ty hTy hOrient i
  choose job A hA using one
  have hDis (j k : J) (hne : j ≠ k) : Disjoint (A j).port.focus (A k).port.focus := by
    rw [(hA j).2.1,(hA k).2.1]
    exact L.request_foci_disjoint M F hF hOrient _ _ j.property.1 k.property.1
      (fun he => hne (Subtype.ext he))
  let t (q : J) := shapeRequestTime (prio (Js.get (job q))) 1 q.val
  have hh := canonical_reduce_mixed_enabled_reads hinit L offers M H
    (H.birthLog_enrolled P hHost hCanon hSeed) hHost hOffer A
    (fun q => (hA q).2.2.2.2.2.2.1) hDis
    (fun q => (hA q).1) (fun q => prio (Js.get (job q)))
    (fun q => hInject (Js.get (job q)) (List.get_mem _ _)) G.shapeBan k t
    (fun q => Or.inr (hA q).2.2.1) (fun q => (hA q).2.2.2.1)
    (fun q => (hA q).2.2.2.2.1) (fun q => (hA q).2.2.2.2.2.1)
  have hEach (q : J) : reducedAssay G.shapeBan k (t q) (A q).root =
      shapeReplayScanner G B k (t q) q.val := by
    unfold reducedAssay shapeReplayScanner reducedRoot
    rw [requestHostFocus_eq q.val (A q).root ((A q).focusEq.trans (hA q).2.1)]
  refine ⟨job, (fun q => (hA q).2.2.2.2.2.2.2), ?_⟩
  simp only [hEach, t] at hh
  exact hh

end
end JSP960.TrueFourCycle


