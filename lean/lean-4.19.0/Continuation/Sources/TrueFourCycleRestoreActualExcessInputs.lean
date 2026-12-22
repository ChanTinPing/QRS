module

public import TrueFourCycleRestoreAnnealedExcess
public import TrueFourCycleHigherOffActualMaskedClockTail
public import TrueFourCycleHigherOffNativeAllBinsEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Filter MeasureTheory JSP960.RemovalTerminalLaw
open scoped Classical Topology
noncomputable section

/-- The prior strict OFF cutoff and price refer to this exact ordered local catalogue,
    not a permutation of a freshly sampled terminal law. -/
theorem restore_external_suffix_eq_registered_roster {n : ℕ} (a b c d : Fin n)
    (all : Finset Offer) (g : Graph) :
    restoreExternalSuffix a b c d all g=higherOffNativeRoster all g (restoreRimVertices a b c d) := by
  unfold restoreExternalSuffix higherOffNativeRoster restoreExterior trimOffers
  apply List.filter_congr
  intro U hU
  have hAll : U∈all := by
    have hh := List.mem_toFinset.mpr hU
    rw [show (suffixCatalog all g).toFinset=liveProposals all g by simp [suffixCatalog]] at hh
    exact Finset.mem_of_mem_filter _ hh
  have hD : nativeRimInternal a b c d U=decide (faceVerts U⊆restoreRimVertices a b c d) := rfl
  rw [hD]
  by_cases hS : faceVerts U⊆restoreRimVertices a b c d <;>
    simp [higherOffInternalMask,hAll,hS]

def restoreRimPacketOfHost {n : ℕ} (a b c d : Fin n) (all : Finset Offer) (g : Graph)
    (F : Finset Edge) (hF : restoreRimSeed g a b c d=F)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<n)
    (D η : ℝ)
    (hPrice : BannedPrivateUpper g (restoreExternalSuffix a b c d all g)
      (nativeTerminalDepth n) (nativeTerminalDepth n) D η 48) :
    RestoreRimPrefixPacket a b c d all g F F.card D η := by
  let e : Fin F.card ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  have hHost (i : Fin F.card) : (e i).val∈g.toFinset := by
    have h : (e i).val∈restoreRimSeed g a b c d := hF.symm ▸ (e i).property
    exact Finset.mem_of_mem_filter _ h
  refine ⟨⟨fun i=>⟨(e i).val,hHost i⟩,?_⟩,?_,hF,hCanon,hBound,hPrice⟩
  · intro i j hij
    exact e.injective (Subtype.ext (congrArg (fun x : HostEdge g => x.val) hij))
  · intro i
    exact hF.symm ▸ (e i).property

theorem restore_registered_one_bank_gate_tail (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ a b c d : Fin n,
      ∀ w : PrefixTrace (lowerCommonSteps n),
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) w →
      let L := restoreExternalSuffix a b c d (physicalCompleteOffers n)
        (host (physicalCompleteGraph n) w)
      ((PriorityClockLaw.clockMeasure clockMeasure)
        {x : OfferType L × Fin 1→ℝ | ¬higherOffTerminalClockGate (nativeTerminalDepth n) x}).toReal
          ≤(n:ℝ)^(-A) := by
  filter_upwards [eventually_higher_off_actual_masked_clock_tail A] with n h
  intro a b c d w hw L
  let Bound (os : List Offer) : Prop :=
    ((PriorityClockLaw.clockMeasure clockMeasure)
      {x : OfferType os × Fin 1→ℝ | ¬higherOffTerminalClockGate (nativeTerminalDepth n) x}).toReal
        ≤(n:ℝ)^(-A)
  change Bound L
  have hL : L = higherOffNativeRoster (physicalCompleteOffers n)
      (host (physicalCompleteGraph n) w) (restoreRimVertices a b c d) :=
    restore_external_suffix_eq_registered_roster _ _ _ _ _ _
  rw [hL]
  exact h w hw (restoreRimVertices a b c d) (restore_rim_labels_card a b c d) 1 (by omega) (by norm_num)

/-- The only prefix dichotomy used for the first-excess integral is the
    common certified guard and the literal induced support. Its accepted
    probability is not divided out. -/
theorem eventually_restore_literal_packet_on_guard :
    ∀ᶠ n : ℕ in atTop, ∀ a b c d : Fin n, ∀ F : Finset Edge,
      ∃ cfg : ∀ w : PrefixTrace (lowerCommonSteps n),
        Option (RestoreRimPrefixPacket a b c d (physicalCompleteOffers n)
          (host (physicalCompleteGraph n) w) F F.card (lowerCommonD n) (3*(n:ℝ)^(-nativeC4CutA/4))),
      ∀ w : PrefixTrace (lowerCommonSteps n),
        traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) w →
        restoreRimSeed (host (physicalCompleteGraph n) w) a b c d=F →
        ∃ R,cfg w=some R := by
  filter_upwards [eventually_higher_off_original_good_prefix 0 (by norm_num) 48] with n hGood
  intro a b c d F
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let see := restoreRimVertices a b c d
  let W := PrefixTrace (lowerCommonSteps n)
  let cfg (w : W) : Option (RestoreRimPrefixPacket a b c d T (host g w) F F.card
      (lowerCommonD n) (3*(n:ℝ)^(-nativeC4CutA/4))) :=
    if h : traceGood (nativeC4Strong n) 0 g w ∧ restoreRimSeed (host g w) a b c d=F then
      let hP := hGood.2.2 w h.1 see (restore_rim_labels_card a b c d)
      some (restoreRimPacketOfHost a b c d T (host g w) F h.2
        (fun e he=>hP.1.canonical e (List.mem_toFinset.mp he)) hP.1.bounded _ _
        (by rw [restore_external_suffix_eq_registered_roster]; exact hP.2.2))
    else none
  refine ⟨cfg,?_⟩
  intro w hw hF
  have h : traceGood (nativeC4Strong n) 0 g w ∧ restoreRimSeed (host g w) a b c d=F := ⟨hw,hF⟩
  unfold cfg
  rw [dite_eq_left h]
  exact ⟨_,rfl⟩

end
end JSP960.TrueFourCycle
