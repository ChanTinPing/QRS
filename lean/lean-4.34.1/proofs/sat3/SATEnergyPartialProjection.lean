module

public import SATEnergyCountableProjection
@[expose] public section

/-! Keep precisely the singleton columns of a finite report.
A nonretained colour is omitted, never charged to a retained column. -/
noncomputable section
open scoped Classical ENNReal Topology
open Finset Filter MeasureTheory Response.SATGraph Response.ER
namespace Response.SATModel.ReverseReport

variable {A J : Type} [Fintype A] (f : A → Option J)

theorem some_total (q : SimplexRow A) (s : Finset J) :
    ∑ j ∈ s, fibreWeight f q.val (some j) ≤ 1 := by
  have h := fibre_total f q (s.image some)
  rwa [sum_image (fun _ _ _ _ h => Option.some.inj h)] at h

def cutRow (q : SimplexRow A) : CompactPosterior J :=
  ⟨fun j => ⟨fibreWeight f q.val (some j), sum_nonneg (fun a _ => q.property.1 a),
    by simpa only [sum_singleton] using some_total f q {j}⟩, some_total f q⟩

theorem cutRow_continuous : Continuous (cutRow f) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  apply Continuous.subtype_mk
  exact continuous_finsetSum _ (fun a _ => SimplexRow.continuous_at a)

variable [Countable J]

def cutLaw (v : ProbabilityMeasure (SimplexRow A)) : ProbabilityMeasure (CompactPosterior J) :=
  ⟨Measure.map (cutRow f) (v : Measure _),
   (Measure.isProbabilityMeasure_map_iff (cutRow_continuous f).measurable.aemeasurable).2
      inferInstance⟩

theorem cut_bary (v : ReportLaw A) (p : Probe.Law A) (h : ReportLaw.Bary p v)
    (c : Bool) (j : J) :
    posteriorBarycentre (cutLaw f (v c) : Measure _) j = ENNReal.ofReal (fibreWeight f p.w (some j)) := by
  have hm : Measurable (fun q => (compactPosteriorCoeff j q : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp (compactPosteriorCoeff j).continuous.measurable
  unfold posteriorBarycentre
  rw [cutLaw, ProbabilityMeasure.coe_mk, lintegral_map hm (cutRow_continuous f).measurable]
  change (∫⁻ q : SimplexRow A, ENNReal.ofReal (fibreWeight f q.val (some j)) ∂(v c : Measure (SimplexRow A))) = _
  have hi (a : A) : Integrable (fun q : SimplexRow A => q.val a) (v c : Measure _) :=
    (SimplexRow.continuous_at a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have aux (s : Finset A) :
      (∫⁻ q : SimplexRow A, ENNReal.ofReal (∑ a ∈ s, q.val a) ∂(v c : Measure _)) =
        ENNReal.ofReal (∑ a ∈ s, p.w a) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_finsetSum s (fun a _ => hi a))
      (Eventually.of_forall fun q => sum_nonneg (fun a _ => q.property.1 a))]
    simp only [integral_finsetSum _ (fun a _ => hi a), h c]
  exact aux _

#print axioms cut_bary
end Response.SATModel.ReverseReport
