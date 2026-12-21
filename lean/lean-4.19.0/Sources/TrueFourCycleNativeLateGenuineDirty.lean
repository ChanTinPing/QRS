module

public import TrueFourCycleNativeLateGenuineCanonicalSix
public import TrueFourCycleNativeLateGenuinePrefixSeed
public import TrueFourCycleNativeSeedDirtyMass
@[expose] public section

/-! Feed a late genuine rejection, using exactly the earlier
prefix-frozen chart and unchanged physical tape, to the canonical
marked two-extra event. No time reweighting or seed-dependent
change of replica order is made. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

set_option maxHeartbeats 6500000 in
theorem trueRaw_six_signed_readout_eq_canonical_brace
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (T : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ) :
    let s := sixGroupedPhysicalStages phys T r t
    let y := x∘scopedReplayClockPhysical ban
    let P := actualPresentation Root g os B hinit
    let f (j : Fin 3) := braceScanRoot P phys.symm q (r j) (t j)
    signedSixReadout ((scopedCatalogueAnswerHistory catalog seed ban q s).run y).2=
      activePassiveBrace (phys T) (f 0) (f 1) (f 2) (braceTape phys.symm (nativeFin2Tape x)) := by
  classical
  intro s y P f
  let J := trueRawSixJob phys T r t x
  let K := actualSixCanonicalJobs hinit phys.symm (phys T) (nativeFin2Tape x)
    (r 0) (r 1) (r 2) (t 0) (t 1) (t 2)
  let getBit (j : MixedJob (Address Root g os B) (Call Root g os B) ℝ) :=
    (timed j.get catalog nextCall q j.root j.cutoff).2
  let bit (j : Fin 6) := getBit (J j)
  have hJ : List.ofFn J=K := true_raw_six_jobs_are_canonical hinit phys T r t x
  have hB : ((scopedCatalogueAnswerHistory catalog seed ban q s).run y).2=List.ofFn bit := by
    rw [scoped_six_actual_answer_list]
    apply congrArg List.ofFn
    funext j
    change (timed (fun (o : Address Root g os B) =>
      y (logicalMarkerOf seed ban o,(sixSelectorMode j).pick phys T o.2))
      catalog nextCall q (r (sixSelectorRoot j)) (t (sixSelectorRoot j))).2=_
    congr 2
    funext o
    change x (scopedReplayClockPhysical ban (predictableScopedReplayClock seed ban o
      ((sixSelectorMode j).pick phys T o.2)))=_
    rw [predictableScopedReplayClock_physical]
    rfl
  rw [hB,signedSixReadout_ofFn]
  have hK : ∀ j : Fin 6, J j=K.get ⟨j.val,by simpa only [show K.length=6 from rfl] using j.isLt⟩ := by
    intro j
    have hAt := congrArg (fun l : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ)=>
      l[j.val]?) hJ
    change (List.ofFn J)[j.val]?=K[j.val]? at hAt
    rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using j.isLt),
      List.getElem?_eq_getElem (by simpa only [show K.length=6 from rfl] using j.isLt),
      List.getElem_ofFn] at hAt
    exact Option.some.inj hAt
  have getBit_eq (a : Call Root g os B) (u : ℝ) (v : Fin m→ℝ) :
      pathBoolWeight (getBit ⟨queryClock phys.symm v∘P.kind,a,u⟩)=braceScanRoot P phys.symm q a u v := by
    exact congrArg (fun w : List (Event (Address Root g os B))×Bool=>pathBoolWeight w.2)
      (timed_forget (queryClock phys.symm v∘P.kind) catalog nextCall q a u)
  have hi (j : Fin 6) : pathBoolWeight (bit j)=pathBoolWeight (getBit
      (K.get ⟨j.val,by simpa only [show K.length=6 from rfl] using j.isLt⟩)) :=
    congrArg (pathBoolWeight∘getBit) (hK j)
  unfold sixSignedScore activePassiveBrace leftDiff pivotDiff
  rw [hi 0,hi 1,hi 2,hi 3,hi 4,hi 5]
  change
    (pathBoolWeight (getBit ⟨_,r 0,t 0⟩) - pathBoolWeight (getBit ⟨_,r 0,t 0⟩)) *
      ((pathBoolWeight (getBit ⟨_,r 1,t 1⟩) - pathBoolWeight (getBit ⟨_,r 1,t 1⟩)) *
        pathBoolWeight (getBit ⟨_,r 2,t 2⟩) + pathBoolWeight (getBit ⟨_,r 1,t 1⟩) *
        (pathBoolWeight (getBit ⟨_,r 2,t 2⟩) - pathBoolWeight (getBit ⟨_,r 2,t 2⟩))) = _
  dsimp only [P] at getBit_eq ⊢
  simp only [getBit_eq,f]
  rfl

set_option maxHeartbeats 7000000 in
theorem genuine_late_physical_rejection_is_existing_marked_dirty_event
    {n : ℕ} {all : Finset Offer} {g : Graph} {T : Offer} {a eta : ℝ}
    (hG : NativeTerminalEndpoint n a all g) (hT : Eligible g T)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (pivot : OfferType (seedDisabledCatalog all g T)) (ban : Finset Offer)
    (hLocal : BannedPrivateUpper g (seedDisabledCatalog all g T) (nativeTerminalDepth n)
      (nativeTerminalDepth n) (lowerCommonD n) eta (2+2*(17*40)))
    (x : RealKeys (seedDisabledCatalog all g T) Bool→ℝ)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : faceEdges T⊆within (extraSupport (faceEdges T)) g.toFinset) :
    let A := nativeSeedSixHost all T hG hT roots t pivot hLocal
    let k := nativeTerminalDepth n
    let r := nativeSeedScanRoot all k hT ∘ roots
    let y := x∘scopedReplayClockPhysical (B:=k) ban
    let s := sixGroupedPhysicalStages A.label.symm pivot r t
    let P := actualPresentation Unit g (seedDisabledCatalog all g T) k A.init
    let J := s.map (fromScopedStage (faceEdges T) ban y)
    let seen := extraSupport (faceEdges T)
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (A.init T hT)) f (mem_faceEdges.mp hf))
    ∀ (pre later : List (Action _ _)) (M : Finset Edge)
      (_hTrace : pre++later=mixedTrace P k J) (h : Chronology P seen (pre++later)),
    let L := (h.prefix P).birthLog P hHost hCanon hSeed
    let C := L.retainedBirths (M∪L.incidentBirthMarks)
    let ext := C.image L.label
    let S := preplantRetainedPairs L C∪L.extra
    L.extra.Nonempty → extraSnapshot P S (seen∪ext) (pre++later)≠∅ →
    signedSixReadout ((scopedCatalogueAnswerHistory catalog (faceEdges T) ban k s).run y).2≠0 →
      nativeFin2Tape x∈nativeSeedSixDirty n all g T pivot.val roots t := by
  classical
  intro A k r y s P J seen hHost pre later M hTrace h L C ext S hOne hReject hActive
  have h2 := genuine_preplant_after_first_contact_later_failure_pays_two_extras
    P hHost h hCanon hSeed M hOne hReject
  have hJ : J=List.ofFn (trueRawSixJob A.label.symm pivot r t x) :=
    trueRawSixJobs_eq_scoped_physical_pullback (faceEdges T) ban A.label.symm pivot r t x
  have hK := true_raw_six_jobs_are_canonical A.init A.label.symm pivot r t x
  have hPivot : A.label.symm pivot=A.pivot := rfl
  have hAll : pre++later=mixedTrace P k (actualSixCanonicalJobs A.init A.label A.pivot
    (nativeFin2Tape x) A.a A.b A.c A.t₁ A.t₂ A.t₃) := by
    rw [hJ,hK,hPivot] at hTrace
    exact hTrace
  rw [hAll] at h2
  have hScore := trueRaw_six_signed_readout_eq_canonical_brace A.init (faceEdges T) ban
    A.label.symm pivot k r t x
  have hW : activePassiveBrace A.pivot (braceScanRoot P A.label k A.a A.t₁)
    (braceScanRoot P A.label k A.b A.t₂) (braceScanRoot P A.label k A.c A.t₃)
      (braceTape A.label (nativeFin2Tape x))≠0 := by
    change signedSixReadout ((scopedCatalogueAnswerHistory catalog (faceEdges T) ban k s).run y).2 =
      activePassiveBrace A.pivot (braceScanRoot P A.label k A.a A.t₁)
        (braceScanRoot P A.label k A.b A.t₂) (braceScanRoot P A.label k A.c A.t₃)
        (braceTape A.label (nativeFin2Tape x)) at hScore
    rwa [hScore] at hActive
  exact true_dirty_six_covers_active_excess hG hT roots t pivot hLocal (nativeFin2Tape x) h2 hW

end
end JSP960.TrueFourCycle

