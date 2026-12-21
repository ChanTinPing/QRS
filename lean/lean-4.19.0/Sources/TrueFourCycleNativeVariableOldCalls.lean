module

public import TrueFourCycleNativeActualPrototypeWords
public import TrueFourCycleNativeOldPinnedWeight
@[expose] public section

/-! Charge a fixed old pin section using possibly different actual
call histories across clock samples. The independent cut request
only sees the physical focus and the removed parent. A decoder
does not have to name the entire past call word to fix a scanner. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped ENNReal BigOperators List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root J Rep A : Type*} [Fintype J] [Fintype Rep] [Fintype A]
variable {g : Graph} {os : List Offer} {B B' : ℕ}

theorem trim_reset_equals_fixed_request_of_banned_parent
    (ban : Finset Offer) (c : Call Root g os B) (u : OfferType os)
    (hU : c.parent=some u) (hBan : u.val∈ban)
    (focus : Finset (CutEdge g)) (hf : c.focus=focus) :
    trimPhysicalReset ban B' c=rootCall () focus := by
  simp [trimPhysicalReset,trimPhysicalParent,rootCall,hU,hBan,hf]

set_option maxHeartbeats 2700000 in
theorem genuine_clean_old_section_with_variable_call_histories
    (hinit : ∀ T∈os,Eligible g T)
    (seen : Finset ℕ) (seed : Finset Edge) (roots : Set (Call Root g os B))
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban ↔ faceEdges T⊆seed)
    (hBanInternal : ∀ T∈ban,faceEdges T⊆seed)
    (key : A↪(OfferType os×Rep)) (dummy : freeIndices key) (pins : A→ℝ)
    (hPin : ∀ a,(key a).1.val∈ban)
    (pick : J→Offer→Rep)
    (d : J→Call Unit g (trimOffers os ban) B') (k : J→ℕ) (t : J→ℝ)
    (L : Set (freeIndices key→ℝ))
    (hActual : ∀ z∈L, ∃ (full : CatalogTape Root g os B) (c : J→Call Root g os B),
      Chronology (actualPresentation Root g os B hinit) seen full ∧
      Causal (actualPresentation Root g os B hinit).next (roots,∅) full ∧
      extraSnapshot (actualPresentation Root g os B hinit) seed seen full=∅ ∧
      (∀ j l,j≠l→Disjoint (physicalCall (c j)).focus (physicalCall (c l)).focus) ∧
      ∀ j, trimPhysicalReset ban B' (c j)=d j ∧
        (k j+1)+(c j).history.back.length≤B+1 ∧ (physicalCall (c j)).focus⊆seed ∧
        Function.Injective (pinnedCorePhysicalPriority key pins pick z j) ∧
        let a := timed (fun a=>pinnedCorePhysicalPriority key pins pick z j a.2)
          catalog nextCall (k j+1) (c j) (t j)
        a.1⊆full ∧ a.2=true) :
    PriorityClockLaw.clockMeasure clockMeasure L ≤
      ∏ j, callMass (d j) (k j+1) (t j) := by
  classical
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let W := Address Unit g (trimOffers os ban) B'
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
    obtain ⟨full,c,hCh,hCa,hZero,hDisj,hJobs⟩ := hActual z hz
    let p := pinnedCorePhysicalPriority key pins pick z
    let raw (j : J) (_ : Unit) := (P j).run (fun a=>overwritePinned key pins z (phys ⟨j,a⟩))
    let orig (j : J) := timed (fun a : W=>p j (thinType ban a.2)) catalog nextCall (k j+1) (d j) (t j)
    have hRaw (j : J) : raw j ()=(reads (orig j).1,(orig j).2) :=
      (timed_reads (fun a : W=>p j (thinType ban a.2)) catalog nextCall (k j+1) (d j) (t j)).symm
    have hOld (j : J) : (orig j).2=true ∧ ((reads (orig j).1).map (fun a=>a.2.val)).Nodup := by
      obtain ⟨hd,hDepth,hFocus,hi,hSub,hPos⟩ := hJobs j
      unfold orig
      rw [←hd]
      exact actual_clean_paid_core_trimmed_assay_reads_nodup hinit seen seed full roots hCh hCa
        hCanon hAll hRoots hZero (p j) hi ban hBan hBanInternal (k j) (t j) (c j) hDepth hFocus hSub hPos
    have hD (j l : J) (hNe : j≠l) :
        ((reads (orig j).1).map (fun a=>a.2.val)).Disjoint ((reads (orig l).1).map (fun a=>a.2.val)) := by
      obtain ⟨hd,_,hFocus,hi,hSub,hPos⟩ := hJobs j
      obtain ⟨hd',_,hFocus',hj,hSub',hPos'⟩ := hJobs l
      unfold orig
      rw [←hd,←hd']
      have hPairs := actual_clean_paid_core_trimmed_assays_read_disjoint (B' := B') hinit seen seed full roots
        hCh hCa hCanon hAll hRoots hZero (p j) (p l) hi hj ban hBan hBanInternal
        (k j) (k l) (t j) (t l) (c j) (c l) hFocus hFocus' (hDisj j l hNe)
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


set_option maxHeartbeats 2700000 in
theorem genuine_old_pin_section_from_variable_incoming_invocations
    (hinit : ∀ T∈os,Eligible g T)
    (seen : Finset ℕ) (seed : Finset Edge) (roots : Set (Call Root g os B))
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban ↔ faceEdges T⊆seed)
    (hBanInternal : ∀ T∈ban,faceEdges T⊆seed)
    (key : A↪(OfferType os×Rep)) (dummy : freeIndices key) (pins : A→ℝ)
    (hPin : ∀ a,(key a).1.val∈ban)
    (pick : J→Offer→Rep)
    (d : J→Call Unit g (trimOffers os ban) B') (k : J→ℕ) (pin : J→A)
    (L : Set (freeIndices key→ℝ))
    (hActual : ∀ z∈L, ∃ (full : CatalogTape Root g os B) (c : J→Call Root g os B),
      Chronology (actualPresentation Root g os B hinit) seen full ∧
      Causal (actualPresentation Root g os B hinit).next (roots,∅) full ∧
      extraSnapshot (actualPresentation Root g os B hinit) seed seen full=∅ ∧
      (∀ j l,j≠l→Disjoint (physicalCall (c j)).focus (physicalCall (c l)).focus) ∧
      ∀ j, trimPhysicalReset ban B' (c j)=d j ∧
        (k j+1)+(c j).history.back.length≤B+1 ∧ (physicalCall (c j)).focus⊆seed ∧
        Function.Injective (pinnedCorePhysicalPriority key pins pick z j) ∧
        let p := fun a : Address Root g os B=>pinnedCorePhysicalPriority key pins pick z j a.2
        ∃ (root : Call Root g os B) (o : Address Root g os B) (cut : ℝ)
          (localHead : CatalogTape Root g os B),
          key (pin j)=(o.2,pick j o.2.val) ∧ ¬RawReach p catalog nextCall (k j+1) root cut ∧
          localHead⊆full ∧ localHead<+:(timed p catalog nextCall (k j+1) root cut).1 ∧
          Action.invoke (c j) o∈localHead)
    (D : ℝ) (β : ℝ≥0∞)
    (hBudget : ∀ j,callMass (d j) (k j+1) (pins (pin j))≤β*weightENN D (pins (pin j))) :
    PriorityClockLaw.clockMeasure clockMeasure L ≤
      β^(Fintype.card J) * ∏ j,weightENN D (pins (pin j)) := by
  classical
  refine (genuine_clean_old_section_with_variable_call_histories hinit seen seed roots hCanon hAll hRoots
    ban hBan hBanInternal key dummy pins hPin pick d k (pins∘pin) L ?_).trans ?_
  · intro z hz
    obtain ⟨full,c,hCh,hCa,hZero,hDisj,hJobs⟩ := hActual z hz
    refine ⟨full,c,hCh,hCa,hZero,hDisj,?_⟩
    intro j
    obtain ⟨hD,hCap,hF,hInj,r,o,cut,localHead,hKey,hRaw,hSub,hPref,hInv⟩ := hJobs j
    let p := fun a : Address Root g os B=>pinnedCorePhysicalPriority key pins pick z j a.2
    obtain ⟨pre,post,hT,hPre⟩ := oldPrefix_membership_extracts_entire_preceding_assay hPref hInv
    have hClock : p o=pins (pin j) := by
      change overwritePinned key pins z (o.2,pick j o.2.val)=_
      rw [←hKey]
      exact overwritePinned_at_pinned_coordinate key pins z (pin j)
    have hPay := actual_timed_positional_captured_prefix p catalog nextCall (k j+1) r cut hRaw hT
    rw [hClock] at hPay
    exact ⟨hD,hCap,hF,hInj,fun a ha=>hSub (hPre (hPay.2 ha)),hPay.1⟩
  · exact (Finset.prod_le_prod' (fun j _=>hBudget j)).trans (by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ])

end
end JSP960.TrueFourCycle


