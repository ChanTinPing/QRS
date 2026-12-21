module

public import TrueFourCycleNativeOwnedTrueReadout
@[expose] public section

/-! Replacing a genuine original physical-root integral by the finite
owner sum costs the already-priced canonical signed loss and one
explicit common raw-depth-complement probability. The actual cut
and every pivot are unchanged. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

set_option maxHeartbeats 700000 in
theorem literal_native_raw_six_mark_measurable [Fintype Root]
    (phys : OfferType os≃Fin m) (p : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) :
    Measurable (literalNativeRawSixMark phys p q r t) := by
  unfold literalNativeRawSixMark
  simp_rw [signedSixReadout_ofFn]
  have h (j : Fin 6) : Measurable (fun x : RealKeys os Bool→ℝ=>
      let Y := trueRawSixJob phys p r t x j
      pathBoolWeight ((timed Y.get catalog nextCall q Y.root Y.cutoff).2)) := by
    let k (x : RealKeys os Bool→ℝ) : Address Root g os B→ℝ :=
      fun o=>x (o.2,(sixSelectorMode j).pick phys p o.2)
    let c := r (sixSelectorRoot j)
    let s := t (sixSelectorRoot j)
    have hGet (u : Address Root g os B) : Measurable (fun x => k x u) :=
      measurable_pi_apply (u.2,(sixSelectorMode j).pick phys p u.2)
    have hS := scanner_measurable k hGet (catalog∘nextCall) q
      (fun _=>s) measurable_const (catalog c)
    intro A _
    change MeasurableSet {x | pathBoolWeight (timed (k x) catalog nextCall q c s).2∈A}
    have hA := hS.event (fun w=>pathBoolWeight w.2∈A)
    convert hA using 1
    ext x
    change pathBoolWeight (timed (k x) catalog nextCall q c s).2 ∈ A ↔
      pathBoolWeight ((JSP960.BookSingleSurvival.Eager.scanner (catalog∘nextCall) q s
        (catalog c)).run (k x)).2 ∈ A
    rw [congrArg Prod.snd (timed_reads (k x) catalog nextCall q c s)]
  unfold sixSignedScore
  exact ((h 0).sub (h 1)).mul ((((h 2).sub (h 3)).mul (h 4)).add
    ((h 3).mul ((h 4).sub (h 5))))

set_option maxHeartbeats 2000000 in
theorem native_true_seed_brace_integral_to_capped_with_one_more_raw_loss
    {n : ℕ} {all : Finset Offer} {G : Graph} {T : Offer}
    (hG : NativeTerminalEndpoint n nativeC4CutA all G) (hT : Eligible G T)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ) (ht : ∀ j,t j≤1)
    (p : OfferType (seedDisabledCatalog all G T))
    (hLocal : BannedPrivateUpper G (seedDisabledCatalog all G T) (nativeTerminalDepth n)
      (nativeTerminalDepth n) (lowerCommonD n) (3*(n:ℝ)^(-nativeC4CutA/4)) (2+2*(17*40))) :
    let os := seedDisabledCatalog all G T
    let q := nativeTerminalDepth n
    let B := 2*q
    let A := nativeSeedSixHost all T hG hT roots t p hLocal
    let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
    let r (j : Fin 3) := nativeSeedScanRoot all B hT (roots j)
    let P := actualPresentation Unit G os B A.init
    let F (j : Fin 3) := physicalRootFunction A.label G (roots j).val (t j)
    let ν : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let μ : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let capped (x : RealKeys os Bool→ℝ) :=
      signedEventCut ((extraSnapshot P (faceEdges T) (faceVerts T)
        (mixedTrace P q (List.ofFn (trueRawSixJob phys p r t x)))).card≤1)
        (literalNativeRawSixMark phys p q r t x)
    |(∫ x,activePassiveBrace A.pivot (F 0) (F 1) (F 2) (braceTape A.label x) ∂μ) -
        ∫ x,capped x ∂ν|≤
       nativeSeedActualCutLossAt n all G T p.val roots t+
        (μ {x|¬seedSixRaw os q x}).toReal := by
  classical
  intro os q B A phys r P F ν μ capped
  let f (x : OfferType os×Fin 2→ℝ) :=
    activePassiveBrace A.pivot (F 0) (F 1) (F 2) (braceTape A.label x)
  let z : (RealKeys os Bool→ℝ)≃ᵐ (OfferType os×Fin 2→ℝ) := nativeFin2TapeEquiv os
  let Active : Set (RealKeys os Bool→ℝ) := z⁻¹' {x|seedSixRaw os q x}
  let Small : Set (RealKeys os Bool→ℝ) := z⁻¹' {x|actualSixExcess A x≤1}
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  have hZ : MeasurePreserving z ν μ :=
    measurePreserving_piCongrLeft (fun _ : OfferType os×Fin 2=>clockMeasure)
      ((Equiv.refl (OfferType os)).prodCongr finTwoEquiv.symm)
  have hActive : MeasurableSet Active :=
    (measurableSet_seedSixRaw os q).preimage z.measurable
  have hSmall : MeasurableSet Small := by
    have hSmallRaw : MeasurableSet {x | actualSixExcess A x≤1} := by
      unfold actualSixExcess
      exact measurableSet_native_six_excess A.init A.label A.pivot A.a A.b A.c A.t₁ A.t₂ A.t₃ q
        (faceEdges T) (extraSupport (faceEdges T)) (·≤1)
    exact hSmallRaw.preimage z.measurable
  have hCap (x : RealKeys os Bool→ℝ) :
      capped x=Small.indicator (literalNativeRawSixMark phys p q r t) x := by
    have hE := native_high_genuine_seed_extra_is_charged_physical_excess hG hT roots t p hLocal x
    have hK : x∈Small↔(extraSnapshot P (faceEdges T) (faceVerts T)
        (mixedTrace P q (List.ofFn (trueRawSixJob phys p r t x)))).card≤1 := by
      change actualSixExcess A (z x)≤1↔_
      rw [show z x=nativeFin2Tape x from nativeFin2TapeEquiv_apply _ x, hE]
    by_cases h : x∈Small
    · rw [Set.indicator_of_mem h]
      exact signedEventCut_true (hK.mp h) _
    · rw [Set.indicator_of_not_mem h]
      exact signedEventCut_false (fun h'=>h (hK.mpr h')) _
  have hc : Measurable capped := by
    rw [funext hCap]
    exact (literal_native_raw_six_mark_measurable phys p q r t).indicator hSmall
  have hb (x : RealKeys os Bool→ℝ) : |capped x|≤1 := by
    rw [hCap]
    by_cases h : x∈Small
    · simpa [h] using literal_native_raw_six_mark_abs_one phys p q r t x
    · simp [h]
  have hAe : ∀ᵐ x ∂ν,Active.indicator capped x=(actualSixClean A).indicator f (z x) := by
    filter_upwards [actual_high_native_capped_mark_eq_true_on_the_common_raw_gate hG hT roots t ht p hLocal]
      with x hx
    have hR : x∈Active↔seedSixRaw os q (nativeFin2Tape x) := by
      change seedSixRaw os q (z x)↔_
      rw [show z x=nativeFin2Tape x from nativeFin2TapeEquiv_apply _ x]
    have hMem : z x∈actualSixClean A↔x∈Active∧x∈Small := Iff.rfl
    by_cases ha : x∈Active <;> by_cases hs : x∈Small
    · have hVal := hx (hR.mp ha)
      simp only [ha,hs,true_and,Set.indicator_of_mem,(hMem.mpr ⟨ha,hs⟩),
        hCap,Set.indicator_of_mem hs]
      exact hVal.trans (by rw [show z x=nativeFin2Tape x from nativeFin2TapeEquiv_apply _ x])
    · rw [Set.indicator_of_mem ha,hCap,Set.indicator_of_not_mem hs,
        Set.indicator_of_not_mem (fun h=>(hs (hMem.mp h).2))]
    · rw [Set.indicator_of_not_mem ha,Set.indicator_of_not_mem (fun h=>(ha (hMem.mp h).1))]
    · rw [Set.indicator_of_not_mem ha,Set.indicator_of_not_mem (fun h=>(ha (hMem.mp h).1))]
  have hTransport := (hZ.integral_comp z.measurableEmbedding ((actualSixClean A).indicator f)).symm
  have hCut : |(∫ x,f x ∂μ)-(∫ x,(actualSixClean A).indicator f x ∂μ)| =
      nativeSeedActualCutLossAt n all G T p.val roots t := by
    unfold nativeSeedActualCutLossAt
    dsimp only
    rw [dif_pos ⟨hG,hT,p.property,hLocal⟩]
  have hErr := integral_signed_discard_by_outer_mass ν capped hc hb Active Activeᶜ hActive
    (Filter.Eventually.of_forall fun _ h _=>h)
  have hM : ν Activeᶜ=μ {x|¬seedSixRaw os q x} := by
    have hPre : Activeᶜ=z ⁻¹' {x|¬seedSixRaw os q x} := by
      ext x
      rfl
    rw [hPre,←hZ.map_eq,z.measurableEmbedding.map_apply]
  rw [hM] at hErr
  calc
    |(∫ x,f x ∂μ)-(∫ x,capped x ∂ν)|≤
        |(∫ x,f x ∂μ)-(∫ x,(actualSixClean A).indicator f x ∂μ)|+
        |(∫ x,(actualSixClean A).indicator f x ∂μ)-(∫ x,capped x ∂ν)| := by
      simpa only [sub_add_sub_cancel] using abs_add_le
        ((∫ x,f x ∂μ)-(∫ x,(actualSixClean A).indicator f x ∂μ))
        ((∫ x,(actualSixClean A).indicator f x ∂μ)-(∫ x,capped x ∂ν))
    _≤_ := by rw [hCut,hTransport,←integral_congr_ae hAe,abs_sub_comm]; exact add_le_add_left hErr _

end
end JSP960.TrueFourCycle
