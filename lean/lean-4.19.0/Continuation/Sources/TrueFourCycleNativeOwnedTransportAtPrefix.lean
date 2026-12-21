module

public import TrueFourCycleNativeOwnedTrueIntegral
public import TrueFourCycleNativeLateNamedPivotEffectiveActualDisabled
@[expose] public section

/-! Original physical brace sum versus the tape-independent owned
roster at one genuine accepted prefix. The two-vector tail is
common to all candidates and is paid explicitly. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 3000000 in
theorem actual_true_brace_sum_to_owned_roster_at_one_prefix
    {n : ℕ} {all : Finset Offer} {G : Graph} {T : Offer}
    (hG : NativeTerminalEndpoint n nativeC4CutA all G) (hT : Eligible G T)
    (roots : Fin 3→{e // e∈faceEdges T}) (hRoots : Function.Injective roots)
    (t : Fin 3→ℝ) (ht : ∀ j,t j≤1) (hq : 0<nativeTerminalDepth n)
    (hLocal : BannedPrivateUpper G (seedDisabledCatalog all G T) (nativeTerminalDepth n)
      (nativeTerminalDepth n) (lowerCommonD n) (3*(n:ℝ)^(-nativeC4CutA/4)) (2+2*(17*40))) :
    let os := seedDisabledCatalog all G T
    let hi := seed_disabled_catalog_eligible all G T
    let q := nativeTerminalDepth n
    let B := 2*q
    let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
    let r (j : Fin 3) := nativeSeedScanRoot all B hT (roots j)
    let F (j : Fin 3) := physicalRootFunction phys.symm G (roots j).val (t j)
    let ν : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let μ : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    |(∑ p : OfferType os,∫ x,activePassiveBrace (phys p) (F 0) (F 1) (F 2) (braceTape phys.symm x) ∂μ) -
      ∑ C∈nativeOwnedCoreRoster n q,∑ p : OfferType os,
        ∫ x,nativeOwnedCellRawScore hi T (roots 0).val C phys p q r t x ∂ν|≤
      (∑ p : OfferType os,nativeSeedActualCutLossAt n all G T p.val roots t) +
        (Fintype.card (OfferType os):ℝ)*(μ {x|¬seedSixRaw os q x}).toReal := by
  classical
  intro os hi q B phys r F ν μ
  let P := actualPresentation Unit G os B hi
  let a (j : Fin 3) : HostEdge G :=
    ⟨(roots j).val,List.mem_toFinset.mpr (eligible_iff_edges.mp hT _ (mem_faceEdges.mp (roots j).property))⟩
  have ha : Function.Injective a := by
    intro i j h
    apply hRoots
    apply Subtype.ext
    exact congrArg (fun e : HostEdge G=>e.val) h
  have hR (i : Fin 3) : r i=rootCall () {a i} := rfl
  have hHost (U : Offer) (hU : U∈os) : faceEdges U⊆G.toFinset :=
    fun e he=>List.mem_toFinset.mpr (eligible_iff_edges.mp (hi U hU) e (mem_faceEdges.mp he))
  have hCan (e : Edge) (he : e∈G.toFinset) : e.1<e.2 :=
    hG.canonical e (List.mem_toFinset.mp he)
  have hSeed : faceEdges T⊆within (faceVerts T) G.toFinset := by
    intro e he
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (eligible_iff_edges.mp hT _ (mem_faceEdges.mp he)),
      face_edge_endpoints he⟩
  have hC (U : Offer) (hLive : faceEdges U⊆G.toFinset) (hUT : U≠T) : U∈os := by
    have hE : Eligible G U := (eligible_iff_edges.mpr fun e he=>List.mem_toFinset.mp (hLive (mem_faceEdges.mpr he)))
    apply (mem_trim_iff _ _ _).mpr
    exact ⟨List.mem_toFinset.mp (hG.full_pool U hE),by simpa using hUT⟩
  have hPart := literal_native_capped_six_integral_is_owned_cells hi T phys q n
    (show 0<B by dsimp [B]; omega) (show q≤B by dsimp [B]; omega) r t a (fun _=>())
    hR ha (fun j=>(roots j).property) hHost hCan hG.bounded hSeed
    (seed_disabled_catalog_enabled all G T) hC
  let capped (p : OfferType os) (x : RealKeys os Bool→ℝ) :=
    signedEventCut ((extraSnapshot P (faceEdges T) (faceVerts T)
      (mixedTrace P q (List.ofFn (trueRawSixJob phys p r t x)))).card≤1)
      (literalNativeRawSixMark phys p q r t x)
  let f (p : OfferType os) (x : OfferType os×Fin 2→ℝ) :=
    activePassiveBrace (phys p) (F 0) (F 1) (F 2) (braceTape phys.symm x)
  have hEach (p : OfferType os) : |(∫ x,f p x ∂μ)-(∫ x,capped p x ∂ν)|≤
      nativeSeedActualCutLossAt n all G T p.val roots t+(μ {x|¬seedSixRaw os q x}).toReal :=
    native_true_seed_brace_integral_to_capped_with_one_more_raw_loss hG hT roots t ht p hLocal
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  have hIc (p : OfferType os) : Integrable (capped p) ν := by
    let A := nativeSeedSixHost all T hG hT roots t p hLocal
    let S : Set (RealKeys os Bool→ℝ) :=
      {x | actualSixExcess A (nativeFin2Tape x)≤1}
    have hSm : MeasurableSet S := by
      have hS : MeasurableSet {x | actualSixExcess A x≤1} := by
        unfold actualSixExcess
        exact measurableSet_native_six_excess A.init A.label A.pivot A.a A.b A.c A.t₁ A.t₂ A.t₃ q
          (faceEdges T) (extraSupport (faceEdges T)) (·≤1)
      have h := hS.preimage (nativeFin2TapeEquiv os).measurable
      simpa only [Set.preimage_setOf_eq,nativeFin2TapeEquiv_apply,S] using h
    have hM (x : RealKeys os Bool→ℝ) : capped p x=
        S.indicator (literalNativeRawSixMark phys p q r t) x := by
      have hE := native_high_genuine_seed_extra_is_charged_physical_excess hG hT roots t p hLocal x
      have hh :
        (extraSnapshot P (faceEdges T) (faceVerts T)
          (mixedTrace P q (List.ofFn (trueRawSixJob phys p r t x)))).card≤1↔x∈S := by
        rw [hE]
        rfl
      unfold capped
      by_cases h : x∈S
      · rw [signedEventCut_true (hh.mpr h),Set.indicator_of_mem h]
      · rw [signedEventCut_false (fun h'=>h (hh.mp h')),Set.indicator_of_not_mem h]
    rw [funext hM]
    exact (integrate_bounded_real ν (literal_native_raw_six_mark_measurable phys p q r t)
      1 (literal_native_raw_six_mark_abs_one phys p q r t)).indicator hSm
  change |(∑ p,∫ x,f p x ∂μ)-
    ∑ C∈nativeOwnedCoreRoster n q,∑ p : OfferType os,
      ∫ x,nativeOwnedCellRawScore hi T (roots 0).val C phys p q r t x ∂ν|≤_
  rw [←hPart]
  change |(∑ p,∫ x,f p x ∂μ)-(∫ x,∑ p,capped p x ∂ν)|≤_
  rw [integral_finset_sum _ (fun p _=>hIc p),←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun p _=>hEach p)).trans_eq ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]

end
end JSP960.TrueFourCycle
