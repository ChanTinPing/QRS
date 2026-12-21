module

public import TrueFourCycleRestoreMasterCoupling
public import TrueFourCycleRestoreRawIntegrandBound
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.Catalog
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 750000 in
/-- Literal actual per-cell weighted comparison. The only pending input
    is pointwise clean readout for the *specified* reference integrand,
    not an additional probability tail. Cap failure is the same W=1
    actual exterior roster, and the positive excess is the paid event. -/
theorem restore_actual_cell_clean_score_error {n J : ℕ} (v : HigherOffTuple n)
    (all : Finset Offer) (g : Graph) (F : Finset Edge) {D η : ℝ}
    (R : RestoreRimPrefixPacket v.1 v.2.1 v.2.2.1 v.2.2.2 all g F J D η)
    (b : ℝ) (hb : b∈Icc (0:ℝ) 1) :
    let a := v.1
    let c := v.2.1
    let d := v.2.2.1
    let e := v.2.2.2
    let off := nativeRimInternal a c d e
    let os := suffixCatalog all g
    let ext := restoreExterior off os
    let k := nativeTerminalDepth n
    let I := Address (Fin J) g ext k
    let P := actualPresentation (Fin J) g ext k (restore_external_suffix_eligible a c d e all g)
    let μ : Measure (OfferType ext×Fin 1→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let ν := restoreMasterLaw I off os clockMeasure
    let f := restoreClockScore os (restoreLiteralOrderScore g b a c d e) ∘
      (restoreMasterPhysical (A:=I) (off:=off) (os:=os))
    let m := (Finset.univ\higherOffCellLive v F).card
    ∀ ref : RestoreMaster I off os→ℝ,Integrable ref ν →
      (∀ᵐ z ∂ν, |ref z|≤2*b^m) →
      (∀ᵐ z ∂ν,
        let y := restoreMasterExterior z
        higherOffTerminalClockGate k y →
        extraSnapshot P (restoreRimSeed g a c d e) (restoreRimVertices a c d e)
          (mixedTrace P k (restoreRimJobs R.edges k y))=∅ →
        f z=ref z) →
      |nativeRimRestoreTerm all g b a c d e-(∫ z,ref z ∂ν)|≤
        4*b^m*((μ {y | restorePaidExcess a c d e all g F J D η R y}).toReal+
          (μ {y | ¬higherOffTerminalClockGate k y}).toReal) := by
  intro a c d e off os ext k I P μ ν f m ref hI hB hClean
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  letI : IsProbabilityMeasure ν := by unfold ν restoreMasterLaw PriorityClockLaw.clockMeasure; infer_instance
  let X := OfferType ext×Fin 1→ℝ
  let gate : Set X := {y | higherOffTerminalClockGate k y}
  let excess : Set X := {y | 1≤(extraSnapshot P (restoreRimSeed g a c d e)
    (restoreRimVertices a c d e) (mixedTrace P k (restoreRimJobs R.edges k y))).card}
  let A := gate∩excess
  let B := gateᶜ
  have hG : MeasurableSet gate := higher_off_actual_clock_guard_measurable ext k 1 (by omega)
  have hE : MeasurableSet excess := restore_actual_first_excess_measurable a c d e all g F R
  have hAsub : A⊆{y | restorePaidExcess a c d e all g F J D η R y} := by
    intro y hy
    exact ⟨hy.1.1,hy.1.2.2 (fun _=>0),hy.2⟩
  have hMaster := restore_master_reproduction (A:=I) (off:=off) (os:=os) clockMeasure
  have hBank := restore_master_one_bank (A:=I) (off:=off) (os:=os) clockMeasure
  have hf0 := restore_literal_raw_clock_integrable v all g b
  have hf : Integrable f ν := (hMaster.integrable_comp hf0.aestronglyMeasurable).mpr hf0
  have hRaw := hMaster.quasiMeasurePreserving.ae (restore_literal_clock_raw_abs_ae v all g b hb F R.seed_exact)
  have hClean' : ∀ᵐ z ∂ν,restoreMasterExterior z∉A → restoreMasterExterior z∉B → f z=ref z := by
    filter_upwards [hClean] with z hz
    intro hA hB
    have hGate : restoreMasterExterior z∈gate := not_not.mp hB
    apply hz hGate
    apply Finset.card_eq_zero.mp
    exact Nat.eq_zero_of_not_pos (fun hp => hA ⟨hGate,hp⟩)
  have hfEq : nativeRimRestoreTerm all g b a c d e=∫ z,f z ∂ν := by
    rw [restore_raw_cell_eq_literal_clock_integral all g b a c d e]
    unfold f
    rw [←hMaster.map_eq]
    refine integral_map hMaster.measurable.aemeasurable ?_
    rw [hMaster.map_eq]
    exact hf0.aestronglyMeasurable
  rw [hfEq]
  refine (restore_coupled_one_bank_error μ ν restoreMasterExterior hBank A B
    (hG.inter hE) hG.compl f ref hf hI b hb.1 m (hRaw.and hB) hClean').trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hAsub)) _)
    (mul_nonneg (by norm_num) (pow_nonneg hb.1 m))

end
end JSP960.TrueFourCycle
