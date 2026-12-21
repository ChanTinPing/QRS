module

public import TrueFourCycleRestorePackedMeasurable
public import TrueFourCycleRestoreActualCellCompare
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory Filter
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical
noncomputable section

def restorePackedIndependentScore {n J : ℕ} (v : HigherOffTuple n) (all : Finset Offer)
    (g : Graph) (es : Fin J ↪ HostEdge g) (T U : Offer) (b : ℝ)
    (z : (RestoreNamed (nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2) (suffixCatalog all g)→ℝ)×
      (Fin J→ℝ)) : ℝ :=
  let rim := nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2
  let C := edge v.1.val v.2.2.1.val
  let lifeOf := restorePhysicalPrivateLife es z.2
  let os := suffixCatalog all g
  restorePackedRimScore b (fun i=>decide (rim i∈g)) (fun i=>lifeOf (rim i)) (lifeOf C)
    (restoreNamedMark z.1 T) (restoreNamedMark z.1 U) (decide (T∈os)) (decide (U∈os))

theorem restore_packed_independent_score_measurable {n J : ℕ} (v : HigherOffTuple n) (all : Finset Offer)
    (g : Graph) (es : Fin J ↪ HostEdge g) (T U : Offer) (b : ℝ) :
    Measurable (restorePackedIndependentScore v all g es T U b) := by
  unfold restorePackedIndependentScore
  apply restore_packed_score_measurable
  · intro i
    exact (restore_physical_private_life_measurable es _).comp measurable_snd
  · exact (restore_physical_private_life_measurable es _).comp measurable_snd
  · exact (restore_named_mark_measurable T).comp measurable_fst
  · exact (restore_named_mark_measurable U).comp measurable_fst

theorem restore_packed_independent_score_missing_bound {n J : ℕ} (v : HigherOffTuple n) (all : Finset Offer)
    (g : Graph) (es : Fin J ↪ HostEdge g) (T U : Offer) (b : ℝ) (hb : b∈Icc (0:ℝ) 1)
    (F : Finset Edge) (hF : restoreRimSeed g v.1 v.2.1 v.2.2.1 v.2.2.2=F)
    (z : (RestoreNamed (nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2) (suffixCatalog all g)→ℝ)×
      (Fin J→ℝ)) :
    |restorePackedIndependentScore v all g es T U b z|≤
      2*b^((Finset.univ\higherOffCellLive v F).card) := by
  let r := nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2
  have hLive : (fun i=>decide (r i∈g)) = fun i=>decide (i∈higherOffCellLive v F) := by
    funext i
    apply Bool.decide_congr
    constructor
    · intro hi
      have hS : r i∈restoreRimSeed g v.1 v.2.1 v.2.2.1 v.2.2.2 :=
        mem_filter.mpr ⟨List.mem_toFinset.mpr hi,restore_rim_endpoints_in_labels v i⟩
      exact mem_filter.mpr ⟨mem_univ _,hF ▸ hS⟩
    · intro hi
      have hS : r i∈restoreRimSeed g v.1 v.2.1 v.2.2.1 v.2.2.2 :=
        hF.symm ▸ (mem_filter.mp hi).2
      exact List.mem_toFinset.mp (Finset.mem_of_mem_filter _ hS)
  have hBound := restore_packed_score_keeps_missing b (higherOffCellLive v F)
    (fun i=>restorePhysicalPrivateLife es z.2 (r i))
    (restorePhysicalPrivateLife es z.2 (edge v.1.val v.2.2.1.val))
    (restoreNamedMark z.1 T) (restoreNamedMark z.1 U)
    (decide (T∈suffixCatalog all g)) (decide (U∈suffixCatalog all g)) hb
  rw [←hLive] at hBound
  exact hBound

set_option maxHeartbeats 1200000 in
theorem restore_actual_one_diag_cell_integral_transfer {n J : ℕ} (v : HigherOffTuple n)
    (all : Finset Offer) (g : Graph) (hg : g.Nodup) (F : Finset Edge) {D η : ℝ}
    (R : RestoreRimPrefixPacket v.1 v.2.1 v.2.2.1 v.2.2.2 all g F J D η)
    (hFull : ∀ e : HostEdge g,e.val∈restoreRimSeed g v.1 v.2.1 v.2.2.1 v.2.2.2 ↔ ∃ i,R.edges i=e)
    (hd : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2)
    (hAbs : edge v.2.1.val v.2.2.2.val∉g)
    (k₀ : ℕ) (hK : k₀+1=nativeTerminalDepth n)
    (hActive : ∃ U∈suffixCatalog all g,nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2 U=true)
    (b : ℝ) (hb : b∈Icc (0:ℝ) 1) :
    let os := suffixCatalog all g
    let off := nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2
    let ext := restoreExterior off os
    let ban := restoreRimBan v.1 v.2.1 v.2.2.1 v.2.2.2 os
    let μ : Measure (OfferType ext×Fin 1→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let W := (Measure.pi fun _ : RestoreNamed off os=>clockMeasure).prod
      (Measure.pi fun i=>nativeEffectivePortLifeLaw (os:=os) (B:=nativeTerminalDepth n) ban k₀ (R.edges i))
    ∃ T U : Offer,
      faceVerts T={v.1.val,v.2.1.val,v.2.2.1.val} ∧
      faceVerts U={v.1.val,v.2.2.1.val,v.2.2.2.val} ∧
      |nativeRimRestoreTerm all g b v.1 v.2.1 v.2.2.1 v.2.2.2-
          (∫ w,restorePackedIndependentScore v all g R.edges T U b w ∂W)|≤
        4*b^((Finset.univ\higherOffCellLive v F).card)*
          ((μ {y | restorePaidExcess v.1 v.2.1 v.2.2.1 v.2.2.2 all g F J D η R y}).toReal+
           (μ {y | ¬higherOffTerminalClockGate (nativeTerminalDepth n) y}).toReal) := by
  intro os off ext ban μ W
  obtain ⟨T,U,hT,hU,dec,hPack,hAgree⟩ := restore_actual_one_diagonal_packed_ae v.1 v.2.1 v.2.2.1 v.2.2.2
    all g hg F R hFull hd hAbs k₀ hK b hActive
  let k := nativeTerminalDepth n
  let I := Address (Fin J) g ext k
  let ν := restoreMasterLaw I off os clockMeasure
  let hE : ext=trimOffers os ban := restore_exterior_eq_trim v.1 v.2.1 v.2.2.1 v.2.2.2 os
  let pack (z : RestoreMaster I off os) :=
    (z.1,fun i=>restoreTaggedPrivateLife ban hE i (R.edges i) k₀ (fun u=>dec z.2 (.inl u)))
  have hPack' : MeasurePreserving pack ν W := hPack
  let f := restorePackedIndependentScore v all g R.edges T U b
  let ref := f ∘ pack
  have hM : Measurable f := restore_packed_independent_score_measurable v all g R.edges T U b
  have hB : ∀ᵐ w ∂W,|f w|≤2*b^((Finset.univ\higherOffCellLive v F).card) :=
    Filter.Eventually.of_forall
      (restore_packed_independent_score_missing_bound v all g R.edges T U b hb F R.seed_exact)
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure W := by unfold W; infer_instance
  have hW : Integrable f W := by
    refine (integrable_const (2*b^((Finset.univ\higherOffCellLive v F).card))).mono' hM.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using hB
  have hI : Integrable ref ν := (hPack'.integrable_comp hW.aestronglyMeasurable).mpr hW
  have hLaw : (∫ w,f w ∂W)=∫ z,ref z ∂ν := by
    rw [←hPack'.map_eq]
    exact integral_map_of_stronglyMeasurable hPack'.measurable hM.stronglyMeasurable
  refine ⟨T,U,hT,hU,?_⟩
  change |nativeRimRestoreTerm all g b v.1 v.2.1 v.2.2.1 v.2.2.2-(∫ w,f w ∂W)|≤_
  rw [hLaw]
  exact restore_actual_cell_clean_score_error v all g F R b hb ref hI
    (hPack'.quasiMeasurePreserving.ae hB) hAgree

end
end JSP960.TrueFourCycle
