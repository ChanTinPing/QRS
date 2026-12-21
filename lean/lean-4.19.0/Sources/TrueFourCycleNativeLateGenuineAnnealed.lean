module

public import TrueFourCycleNativeLateGenuineDirty
@[expose] public section

/-! The genuine part of the late diagnostic can be unioned over
all compatible decoded preplants without paying their number.
For a given raw pivot it is a subset of the one original
marked two-extra event. The row/order choices may be selected
from the prefix, not given as an extra probability input. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity MeasureTheory Filter Set
open scoped List BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeSeedGenuineLateLoss (n : ℕ) (all : Finset Offer) (g : Graph) (T pivot : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ) :
    Set (RealKeys (seedDisabledCatalog all g T) Bool→ℝ) :=
  {x | ∃ (hT : Eligible g T) (hP : pivot∈(seedDisabledCatalog all g T).toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : faceEdges T⊆within (extraSupport (faceEdges T)) g.toFinset)
    (ban : Finset Offer),
    let os := seedDisabledCatalog all g T
    let k := nativeTerminalDepth n
    let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
    let init := seed_disabled_catalog_eligible all g T
    let r := nativeSeedScanRoot all k hT∘roots
    let s := sixGroupedPhysicalStages phys ⟨pivot,hP⟩ r t
    let y := x∘scopedReplayClockPhysical (B:=k) ban
    let P := actualPresentation Unit g os k init
    let J := s.map (fromScopedStage (faceEdges T) ban y)
    let seen := extraSupport (faceEdges T)
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (init T hT)) f (mem_faceEdges.mp hf))
    ∃ (pre later : List (Action _ _)) (M : Finset Edge)
      (_hTrace : pre++later=mixedTrace P k J) (h : Chronology P seen (pre++later)),
      let L := (h.prefix P).birthLog P hHost hCanon hSeed
      let C := L.retainedBirths (M∪L.incidentBirthMarks)
      let ext := C.image L.label
      let S := preplantRetainedPairs L C∪L.extra
      L.extra.Nonempty ∧ extraSnapshot P S (seen∪ext) (pre++later)≠∅ ∧
      signedSixReadout ((scopedCatalogueAnswerHistory catalog (faceEdges T) ban k s).run y).2≠0}

theorem genuine_late_loss_subset_of_native_dirty {n : ℕ} {all : Finset Offer} {g : Graph}
    {T pivot : Offer} {a eta : ℝ}
    (hG : NativeTerminalEndpoint n a all g)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (hLocal : BannedPrivateUpper g (seedDisabledCatalog all g T) (nativeTerminalDepth n)
      (nativeTerminalDepth n) (lowerCommonD n) eta (2+2*(17*40))) :
    nativeSeedGenuineLateLoss n all g T pivot roots t ⊆
      nativeFin2Tape ⁻¹' nativeSeedSixDirty n all g T pivot roots t := by
  rintro x ⟨hT,hp,hCanon,hSeed,ban,pre,later,M,hTrace,h,hQ,hR,hActive⟩
  exact genuine_late_physical_rejection_is_existing_marked_dirty_event hG hT roots t ⟨pivot,hp⟩
    ban hLocal x hCanon hSeed pre later M hTrace h hQ hR hActive

set_option maxHeartbeats 9700000 in
theorem eventually_native_genuine_late_loss_mass :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ),
      let all := physicalCompleteOffers n
      let g := physicalCompleteGraph n
      let steps := lowerCommonSteps n
      let good := nativeC4Strong n
      let os (h : PrefixTrace steps) := seedDisabledCatalog all (host g h) T
      (∑ p : ↑all,mixedClockMass (prefixLaw all steps g)
        (fun h => (PriorityClockLaw.clockMeasure clockMeasure :
          Measure (RealKeys (os h) Bool→ℝ)))
        (fun h=>{x | traceGood good 0 g h ∧
          x∈nativeSeedGenuineLateLoss n all (host g h) T p.val roots t})) ≤
        2*(n:ℝ)^(-17:ℝ)+41*(n:ℝ)^(-9/4:ℝ)+(n:ℝ)^(-16:ℝ) := by
  let a := nativeC4CutA
  have ha : 0<a := native_c4_cut_a_pos
  have hThin : a≤2*(1/10000000000:ℝ) := by
    simpa only [sharedCutEta] using native_c4_cut_a_thin
  filter_upwards [eventually_native_seed_dirty_mass,eventually_native_seed_disabled_banned ha hThin (2+2*(17*40)),
    eventually_canonical_native_C4_handoff] with n hDirty hBan hPhys
  intro T roots t all g steps good os
  refine le_trans ?_ (hDirty T roots t)
  unfold nativeSeedDirtyMass
  apply Finset.sum_le_sum
  intro pivot _
  unfold mixedClockMass
  apply Finset.sum_le_sum
  intro h hh
  apply mul_le_mul_of_nonneg_left _ ((prefixLaw all steps g).weight_nonneg h hh)
  rw [←nativeFin2Tape_measure_preimage (os h)]
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure (PriorityClockLaw.clockMeasure clockMeasure :
      Measure (RealKeys (os h) Bool→ℝ)) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro x hx
  obtain ⟨hg,hX⟩ := hx
  have hEnd : nativeC4Strong n steps (host g h) := by
    simpa only [zero_add] using native_c4_trace_endpoint good h hg
  have hG : NativeTerminalEndpoint n a all (host g h) :=
    (hPhys _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
  exact ⟨hg,genuine_late_loss_subset_of_native_dirty hG roots t
    (hBan all _ hG T) hX⟩

end
end JSP960.TrueFourCycle

