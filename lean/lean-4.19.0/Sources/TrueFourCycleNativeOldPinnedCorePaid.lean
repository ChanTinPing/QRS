module

public import TrueFourCycleNativeCleanAssayNoDup
public import TrueFourCyclePinnedSectionsNoRead
public import TrueFourCycleMixedPhysicalMass
@[expose] public section

/-! Price a whole fixed section of old positive paired assays on
the actual mixed bank. The chronology, rather than a hypothetical
joint independent scanner law, supplies all no-repeated-read
certificates. All fixed pins are named core types, so none can
be read by the private rerooted assay. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root J Rep A : Type*} [Fintype J] [Fintype Rep] [Fintype A]
variable {g : Graph} {os : List Offer} {B B' : ℕ}

def pinnedCorePhysicalPriority (key : A↪(OfferType os×Rep)) (pins : A→ℝ)
    (pick : J→Offer→Rep) (z : freeIndices key→ℝ) (j : J) (a : OfferType os) : ℝ :=
  overwritePinned key pins z (a,pick j a.val)

set_option maxHeartbeats 2700000 in
theorem genuine_clean_old_core_section_mass
    (hinit : ∀ T∈os,Eligible g T)
    (seen : Finset ℕ) (seed : Finset Edge) (roots : Set (Call Root g os B))
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban ↔ faceEdges T⊆seed)
    (hBanInternal : ∀ T∈ban,faceEdges T⊆seed)
    (key : A↪(OfferType os×Rep)) (dummy : freeIndices key) (pins : A→ℝ)
    (hPin : ∀ a,(key a).1.val∈ban)
    (pick : J→Offer→Rep)
    (c : J→Call Root g os B) (k : J→ℕ) (t : J→ℝ)
    (hDepth : ∀ j,(k j+1)+(c j).history.back.length≤B+1)
    (hFocus : ∀ j,(physicalCall (c j)).focus⊆seed)
    (hDisj : ∀ j k,j≠k→Disjoint (physicalCall (c j)).focus (physicalCall (c k)).focus)
    (L : Set (freeIndices key→ℝ))
    (hActual : ∀ z∈L, ∃ full,
      Chronology (actualPresentation Root g os B hinit) seen full ∧
      Causal (actualPresentation Root g os B hinit).next (roots,∅) full ∧
      extraSnapshot (actualPresentation Root g os B hinit) seed seen full=∅ ∧
      ∀ j, Function.Injective (pinnedCorePhysicalPriority key pins pick z j) ∧
        let a := timed (fun a=>pinnedCorePhysicalPriority key pins pick z j a.2)
          catalog nextCall (k j+1) (c j) (t j)
        a.1⊆full ∧ a.2=true) :
    PriorityClockLaw.clockMeasure clockMeasure L ≤
      ∏ j, callMass (trimPhysicalReset ban B' (c j)) (k j+1) (t j) := by
  classical
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let W := Address Unit g (trimOffers os ban) B'
  let d := fun j=>trimPhysicalReset ban B' (c j)
  let P (j : J) := scanner (catalog∘nextCall) (k j+1) (t j) (catalog (d j))
  let phys (z : Σ _ : J,W) : OfferType os×Rep :=
    (thinType ban z.2.2,pick z.1 z.2.2.val)
  apply (pinned_section_assays_upper key dummy pins clockMeasure P phys
    (fun j=>scanner_measurable (fun x : W→ℝ=>x) (fun a=>measurable_pi_apply a)
      _ _ (fun _=>t j) measurable_const _)
    (fun j=>scanner_measurable (fun z : freeIndices key→ℝ=>fun a : W=>z (freeOrDummy key dummy (phys ⟨j,a⟩)))
      (fun a=>measurable_pi_apply (freeOrDummy key dummy (phys ⟨j,a⟩))) _ _
      (fun _=>t j) measurable_const _) L ?_).trans_eq
  · apply Finset.prod_congr rfl
    intro j _
    rfl

  · intro z hz
    obtain ⟨full,hCh,hCa,hZero,hJobs⟩ := hActual z hz
    let p := pinnedCorePhysicalPriority key pins pick z
    let raw (j : J) (_ : Unit) := (P j).run (fun a=>overwritePinned key pins z (phys ⟨j,a⟩))
    let orig (j : J) := timed (fun a : W=>p j (thinType ban a.2)) catalog nextCall (k j+1) (d j) (t j)
    have hRaw (j : J) : raw j ()=(reads (orig j).1,(orig j).2) :=
      (timed_reads (fun a : W=>p j (thinType ban a.2)) catalog nextCall (k j+1) (d j) (t j)).symm
    have hOld (j : J) : (orig j).2=true ∧ ((reads (orig j).1).map (fun a=>a.2.val)).Nodup := by
      obtain ⟨hi,hSub,hPos⟩ := hJobs j
      exact actual_clean_paid_core_trimmed_assay_reads_nodup hinit seen seed full roots hCh hCa
        hCanon hAll hRoots hZero (p j) hi ban hBan hBanInternal (k j) (t j) (c j) (hDepth j) (hFocus j) hSub hPos
    have hD (j l : J) (hNe : j≠l) :
        ((reads (orig j).1).map (fun a=>a.2.val)).Disjoint ((reads (orig l).1).map (fun a=>a.2.val)) := by
      obtain ⟨hi,hSub,hPos⟩ := hJobs j
      obtain ⟨hj,hSub',hPos'⟩ := hJobs l
      have hPairs := actual_clean_paid_core_trimmed_assays_read_disjoint (B' := B') hinit seen seed full roots
        hCh hCa hCanon hAll hRoots hZero (p j) (p l) hi hj ban hBan hBanInternal
        (k j) (k l) (t j) (t l) (c j) (c l) (hFocus j) (hFocus l) (hDisj j l hNe)
        hSub hSub' hPos hPos'
      apply List.disjoint_left.mpr
      intro a ha hb
      exact (Finset.disjoint_left.mp hPairs.2.2) (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
    have hCert : certifiedFiber raw (fun z=>z.2.2.val) () := by
      refine ⟨fun j=>?_,fun j=>?_,fun j k hNe=>?_⟩
      · rw [hRaw]; exact (hOld j).1
      · rw [hRaw]; exact (hOld j).2
      · rw [hRaw,hRaw]; exact hD j k hNe
    refine ⟨certifiedFiber_refine_key raw (fun z=>z.2.2.val) phys
      (fun a : OfferType os×Rep=>a.1.val) (fun _=>rfl) () hCert,?_⟩
    intro j a _ hIn
    obtain ⟨i,hi⟩ := hIn
    have hEq : (key i).1.val=a.2.val := congrArg (fun a : OfferType os×Rep=>a.1.val) hi
    exact ((mem_trim_iff os ban a.2.val).mp (List.mem_toFinset.mp a.2.property)).2 (hEq ▸ hPin i)

end
end JSP960.TrueFourCycle

