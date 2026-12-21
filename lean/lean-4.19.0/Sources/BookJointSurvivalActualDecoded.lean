module

public import BookJointSurvivalShapeOffers
@[expose] public section

/-! In the completed positive branch the deterministic decoded request
family all passes on the physical tape and has disjoint read supports.
This is a simultaneous statement, not per-request existential mass. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open PhysicalInvocation

noncomputable def shapeReplayScanner {g : Graph} {os : List Offer}
    (F : LabelledPlane PhysicalShapeNode) (B D : ℕ) (cut : ℝ) (q : ShapeAssayRequest) :
    Program (Address Unit g (trimOffers os F.shapeBan) B) ℝ Bool :=
  Eager.scanner (catalog ∘ nextCall) D cut (catalog (rootCall () (requestHostFocus g q)))

set_option maxHeartbeats 1600000 in
theorem canonical_actual_decoded_checks {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T)
    (prio : Offer → ℝ) (hPrio : Function.Injective (fun z : OfferType os => prio z.val))
    (D : ℕ) (t : ℝ) (cs : List (Call Root g os B)) (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ cs, coversFocus seen (physicalCall c).focus)
    (hRootSeed : ∀ c ∈ cs, (physicalCall c).focus ⊆ seed)
    (hCompleteRoots : ∀ e ∈ seed, ∃ c ∈ cs, (physicalCall c).focus = {e} ∧
      (physicalCall c).parent = none)
    (hDistinct : (cs.map Call.root).Nodup)
    (hDepth : ∀ c ∈ cs, D + c.history.back.length ≤ B+1)
    (hNo : ∀ c ∈ cs, ¬ RawReach (fun o => prio o.2.val) catalog nextCall D c t)
    (hPass : (timedBook (fun o => prio o.2.val) catalog nextCall D t cs).2 = true)
    (offers : Finset Offer) (hO : ∀ T ∈ os, T ∈ offers) :
    let P₀ := actualPresentation Root g os B hinit
    let get : Address Root g os B → ℝ := prio ∘ P₀.kind
    let xs := (timedBook get catalog nextCall D t cs).1
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let H := timedBook_safe P₀ get D t cs seen hRoots
    let V := H.birthLog P₀ hHost hCanon hSeed
    let M := V.repairMarks offers
    ∀ (F : LabelledPlane (Edge ⊕ Fin (firstIntroductions seen (timelineVisits P₀ xs)).length)),
      (∀ x p, (x,p) ∈ F.entries none ↔
        x ∈ (V.bipartiteRetention M).nodes ∧ V.bipartiteParent x = p) →
      let G := F.mapNodes V.visibleShapeNode
      let J := {q // q ∈ G.shapeRequests seed M}
      certifiedFiber (J := J) (Addr := fun _ => Address Unit g (trimOffers os G.shapeBan) B)
        (fun q (_ : Unit) => (shapeReplayScanner G B D (shapeRequestTime prio t q.val) q.val).run
          (fun o => prio o.2.val))
        (fun p => p.2.2.val) () := by
  classical
  intro P₀ get xs hHost H V M F hF G J
  let ty := actualBirthType hinit seen xs
  have hTy := canonical_actual_birth_verts hinit hHost H hCanon hSeed
  have hOrient := canonical_birthLog_ordered hinit hHost H hCanon hSeed
  have hBan : G.shapeBan = V.retainedBirthTypes M ty := V.shapeBan_eq M F hF hOrient ty hTy
  have one (q : J) : ∃ ev : AssayEvidence P₀ V offers M xs,
      ev.block.Sublist xs ∧ ev.port.focus = shapeRequestFocus q.val ∧
      ((physicalCall ev.root).parent = none ∨ ∃ T ∈ G.shapeBan, (physicalCall ev.root).parent = some T) ∧
      ev.block = (timed get catalog nextCall D ev.root (shapeRequestTime prio t q.val)).1 ∧
      (∀ c o, Action.invoke c o ∈ ev.block → o.2.val ∉ G.shapeBan) ∧
      (timed get catalog nextCall D ev.root (shapeRequestTime prio t q.val)).2 = true := by
    obtain ⟨q,hq⟩ := q
    cases q with
    | inl e =>
      change Sum.inl e ∈ G.shapeRequests seed M at hq
      have he : e ∈ seed ∧ e ∉ G.visibleResourceSet := by
        simpa [LabelledPlane.shapeRequests] using hq
      have hOff : e ∉ V.asResourceForest.retain M :=
        (V.visibleResources_eq M F hF) ▸ he.2
      obtain ⟨c,hC,hFocus,hParent⟩ := hCompleteRoots e he.1
      obtain ⟨hp,hs,ev,hle,hr,hB,hPort⟩ := canonical_untouched_evidence hinit prio D t cs seed seen
        hCanon hSeed hEnabled hRoots hRootSeed hPass offers hO c e hC hFocus hOff
      refine ⟨ev,hle,hPort,Or.inl (hr.symm ▸ hParent),?_ ,?_,?_⟩
      · change ev.block = (timed get catalog nextCall D ev.root t).1
        rw [hr]
        exact hB
      · intro a o hIn
        rw [hBan]
        exact hs a o (hB ▸ hIn)
      · change (timed get catalog nextCall D ev.root t).2 = true
        simpa [hr] using hp
    | inr p =>
      change Sum.inr p ∈ G.shapeRequests seed M at hq
      have hP : G.visiblePairCut M p.1 p.2 := by
        exact (show (p.1 ∈ G.visibleBirthList ∧ p.2 ∈ G.visibleBirthList) ∧ G.visiblePairCut M p.1 p.2 by
          simpa [LabelledPlane.shapeRequests] using hq).2
      obtain ⟨i,j,b,d,hSrc,hDst,hTw,hL⟩ := V.pair_request_actual M F hF hOrient p.1 p.2 hP
      rcases p with ⟨src,dst⟩
      change src = _ at hSrc
      change dst = _ at hDst
      subst src
      subst dst
      have hPref : (timedBook (fun o => prio o.2.val) catalog nextCall D t cs).1 = xs++[] := by
        exact (List.append_nil xs).symm
      obtain ⟨a,c,hA,hParent,hYes,hSafe,ev,hSub,hRoot,hBlock,hFocus⟩ :=
        canonical_native_common_evidence hinit prio D t cs seed seen hCanon hSeed hEnabled hRoots
          hRootSeed hDistinct hDepth hNo hPref offers hO i j b d hL hTw
      have hTime : shapeRequestTime prio t (.inr ((V.label j,V.pivot j),(V.label i,V.pivot i))) = prio a := by
        change prio (shapeBirthOffer (V.label i,V.pivot i)) = prio a
        rw [V.shapeBorn_offer_eq ty hTy hOrient i,hA]
      have hParBan : ty j ∈ G.shapeBan := by
        rw [hBan]
        have hj := ((V.asResourceForest.mem_chainNodes_iff M _).mp hL.1).1
        exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,hj⟩,rfl⟩
      refine ⟨ev,hSub,?_ ,Or.inr ⟨ty j,hParBan,hRoot.symm ▸ hParent⟩,?_ ,?_,?_⟩
      · rw [shapeRequestFocus,V.canonical_spoke_recovery j false (hOrient j),
          V.canonical_spoke_recovery j true (hOrient j)]
        exact hFocus
      · rwa [hRoot,hTime]
      · intro u o hIn
        rw [hBan]
        exact hSafe u o (hBlock ▸ hIn)
      · rwa [hRoot,hTime]
  let A (q : J) := Classical.choose (one q)
  have HA : ∀ q : J, _ := fun q => Classical.choose_spec (one q)
  have hDis (j k : J) (hne : j ≠ k) : Disjoint (A j).port.focus (A k).port.focus := by
    rw [(HA j).2.1,(HA k).2.1]
    exact V.request_foci_disjoint M F hF hOrient _ _ j.property k.property
      (fun he => hne (Subtype.ext he))
  have Hcert := canonical_reduce_assay_family hinit V offers M H
    (timed_canonical_book_nodup get D t cs hDistinct hDepth)
    (H.birthLog_enrolled P₀ hHost hCanon hSeed) hHost hEnabled hO A hDis
    (fun q => (HA q).1) prio hPrio G.shapeBan D (fun q => shapeRequestTime prio t q.val)
    (fun q => (HA q).2.2.1) (fun q => (HA q).2.2.2.1)
    (fun q => (HA q).2.2.2.2.1) (fun q => (HA q).2.2.2.2.2)
  have hEach (q : J) :
      reducedAssay G.shapeBan D (shapeRequestTime prio t q.val) (A q).root =
        shapeReplayScanner G B D (shapeRequestTime prio t q.val) q.val := by
    unfold reducedAssay shapeReplayScanner reducedRoot
    rw [requestHostFocus_eq q.val (A q).root ((A q).focusEq.trans (HA q).2.1)]
  simpa only [hEach] using Hcert

end JSP960.BookJointSurvival.Timeline
