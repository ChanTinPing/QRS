module

public import SATReverseActualWindowMask
public import SATReverseExactConcealCoupling
@[expose] public section

/-! The physical same-tree coupling for XXV(5): condition on the old
full shape, keep every sibling unchanged, replace only the designated
frontier subtree by an independent true stationary bare window.
Before the two bit tilts, both original and masked marginals are exact. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def physicalWindowRefreshSource (k d : ℕ) (s : BareShape d) (lab : ShapeLeaves d s→BareShape k)
    (i : ShapeLeaves d s) : Measure ((ShapeLeaves d s→FieldWindow k)×FieldWindow k) :=
  refreshSource (bareWindowLaw k).toMeasure i (frontierOutside k d lab i)
    (reportFibre (readBareShape k) (lab i))

theorem exact_physical_window_refresh {B : Type} [MeasurableSpace B] (k d : ℕ)
    (s : BareShape d) (lab : ShapeLeaves d s→BareShape k) (i : ShapeLeaves d s)
    (hs : actualCutMass k d s≠0)
    (hLive : (cutFrontier k d s)
      (frontierOutside k d lab i ∩ ((fun z : ShapeLeaves d s→FieldWindow k => z i) ⁻¹'
        reportFibre (readBareShape k) (lab i))) ≠ 0)
    (g : FieldWindow (k+d)→B) (hg : Measurable g) :
    let C := (physicalWindowRefreshSource k d s lab i).map
      (refreshOraclePair i (g ∘ cutWindow k d s))
    C.map Prod.fst =
      (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure
          (reportFibre (readBareShape (k+d)) (cutBareShape k d s lab))).map g ∧
    C.map Prod.snd = (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure
      (physicalMaskedShapeCell k d s lab i)).map g := by
  rw [actual_cut_full_given k d s lab i hs,actual_cut_masked_given k d s lab i hs,
    Measure.map_map hg (cutWindow_measurable k d s),Measure.map_map hg (cutWindow_measurable k d s)]
  exact refreshOraclePair_exact (bareWindowLaw k).toMeasure i
    (hg.comp (cutWindow_measurable k d s)) (frontierOutside_measurable k d lab i)
    (reportFibre_measurable (readBareShape_measurable k) _)
    (fun p => frontierOutside_update k d lab i p.1 p.2) hLive

theorem exact_physical_window_refresh_of_live {B : Type} [MeasurableSpace B] (k d : ℕ)
    (s : BareShape d) (lab : ShapeLeaves d s→BareShape k) (i : ShapeLeaves d s)
    (hOld : (bareWindowLaw (k+d)).toMeasure
       (reportFibre (readBareShape (k+d)) (cutBareShape k d s lab)) ≠ 0)
    (g : FieldWindow (k+d)→B) (hg : Measurable g) :
    let C := (physicalWindowRefreshSource k d s lab i).map
      (refreshOraclePair i (g ∘ cutWindow k d s))
    C.map Prod.fst =
      (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure
          (reportFibre (readBareShape (k+d)) (cutBareShape k d s lab))).map g ∧
    C.map Prod.snd = (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure
      (physicalMaskedShapeCell k d s lab i)).map g := by
  let A := reportFibre (readWindowPrefix k d) s
  let R := reportFibre (readBareShape (k+d)) (cutBareShape k d s lab)
  have hR : R ⊆ A := (fullShape_sub_masked k d s lab i).trans
    (physicalMaskedShapeCell_sub_prefix k d s lab i)
  have hs : actualCutMass k d s ≠ 0 := by
    intro h
    exact hOld (nonpos_iff_eq_zero.mp ((measure_mono hR).trans_eq h))
  have hLive : (cutFrontier k d s)
      (frontierOutside k d lab i ∩ ((fun z : ShapeLeaves d s→FieldWindow k => z i) ⁻¹'
        reportFibre (readBareShape k) (lab i))) ≠ 0 := by
    intro H
    rw [frontierOutside_with_last] at H
    rw [← Measure.map_apply (cutWindow_measurable k d s)
      (reportFibre_measurable (readBareShape_measurable _) _),← actual_cut_given_prefix k d s hs,
      cond_apply (reportFibre_measurable (readWindowPrefix_measurable k d) s),
      Set.inter_eq_right.mpr hR, mul_eq_zero] at H
    exact H.elim (fun e=>ENNReal.inv_ne_zero.mpr (actualCutMass_ne_top k d s) e) hOld
  exact exact_physical_window_refresh k d s lab i hs hLive g hg

#print axioms exact_physical_window_refresh_of_live
end Response.SATModel.ReverseReport
