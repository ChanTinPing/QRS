module

public import TrueFourCycleStoppedMixedLexClock
public import TrueFourCycleMixedClosedMass
@[expose] public section

/-! The capped old-forest mixed clock certificate: actual stopped
trace implies the same fixed-key chamber and disjoint paid replay as a
complete mixed trace. The final oversized star is not a paid query. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1900000 in
theorem actual_stopped_mixed_decoded_raw_certificate
    {Root : Type*} {g : Graph} {os : List Offer} {B W : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T)
    (k : ℕ) (seen : Finset ℕ) (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (roots : Set (Call Root g os B)) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hSeen : ∀ J ∈ Js, coversFocus seen (physicalCall J.root).focus)
    (hRoot : ∀ J ∈ Js, (physicalCall J.root).parent = none)
    (prio : MixedJob (Address Root g os B) (Call Root g os B) ℝ → Offer → ℝ)
    (hPrio : ∀ J ∈ Js, J.get = fun o => prio J o.2.val)
    (hInject : ∀ J ∈ Js, Function.Injective (fun o : OfferType os => prio J o.val))
    (hDepth : ∀ J ∈ Js, k + J.root.history.back.length ≤ B+1)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset) (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ roots, (physicalCall c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (hCap : ∀ J ∈ Js, ¬ rawOfferWalkWithin offers (prio J) k)
    (extraMarks : Finset Edge)
    (x : OfferType os × Fin W → ℝ) (tag : Offer → Fin Js.length)
    (replica : Fin Js.length → Offer → Fin W)
    (hRaw : ∀ j : Fin Js.length, prio (Js.get j) = rawReplicaPriority os x (replica j))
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
    (∀ i, (tag (ty i)).val = mixedBirthJobTag P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix i)) →
    ∀ (F : LabelledPlane (Edge ⊕ Fin (firstIntroductions seen (timelineVisits P xs)).length)),
      (∀ a p, (a,p) ∈ F.entries none ↔
        a ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent a = p) →
      let G := F.mapNodes L.visibleShapeNode
      let J := selectedPairedShapeRequests G seed M
      let pick (q : J) := replica (tag (selectedPairOffer q))
      G.shapeClockOrder M (mixedLexClock (fun T => (tag T).val)
        (rawReplicaPriority os x (fun T => replica (tag T) T))) ∧
      certifiedFiber (Addr := fun _ : J => Address Unit g (trimOffers os G.shapeBan) B)
        (fun q (_ : Unit) =>
          (shapeReplayScanner G B k (shapeRequestTime (rawReplicaPriority os x (pick q)) 1 q.val)
            q.val).run (fun o => rawReplicaPriority os x (pick q) o.2.val))
        (fun p => p.2.2.val) () := by
  intro P hHost H L ty M hTag F hF G J pick
  have hTy := canonical_actual_birth_verts hinit hHost H hCanon hSeed
  have hOrient := canonical_birthLog_ordered hinit hHost H hCanon hSeed
  have hRep (i : Fin (firstIntroductions seen (timelineVisits P xs)).length) :
      rawReplicaPriority os x (fun T => replica (tag T) T) (ty i) =
        clockAtPhysicalBirthJob P k seen Js prio (stoppedMixedBirthIndex P k Js seen hPrefix i) (ty i) := by
    unfold clockAtPhysicalBirthJob
    have hh : (⟨mixedBirthJobTag P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix i),mixedBirthJobTag_lt_len P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix i)⟩ :
        Fin Js.length) = tag (ty i) := Fin.ext (hTag i).symm
    rw [hh,hRaw]
    simp only [rawReplicaPriority]
  have hLex := actual_stopped_mixed_decoded_lex_clock_order P k seen Js roots hRootSet
    hSeen hRoot prio (fun J hJ => hPrio J hJ) hHost hCanon seed hSeed hEnabled hRoots
    offers hOffer xs hPrefix ty M Finset.subset_union_left hTy hOrient F hF (fun T => (tag T).val)
    (rawReplicaPriority os x (fun T => replica (tag T) T)) hTag hRep
  obtain ⟨s,hS,hFibre⟩ := canonical_stopped_mixed_decoded_pairs hinit k seen Js roots hRootSet
    hSeen prio hPrio hInject hDepth hCanon seed hSeed hEnabled hRoots offers hOffer hCap extraMarks xs hPrefix F hF
  have hEq (q : J) : s q = tag (selectedPairOffer q) := by
    obtain ⟨i,hi,hj⟩ := hS q
    apply Fin.ext
    rw [hi,hTag]
    exact hj
  refine ⟨hLex,?_⟩
  unfold certifiedFiber at hFibre ⊢
  simpa only [hRaw,hEq,pick] using hFibre

end
end JSP960.TrueFourCycle

