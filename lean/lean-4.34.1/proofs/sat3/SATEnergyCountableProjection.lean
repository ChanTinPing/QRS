module

public import Response.SATGraph.ReportSpace
public import SATReverseCountablePosteriorPortTilt
@[expose] public section

/-! Push a finite simplex law to the compact countable posterior cube.
A decoding need not be injective (the discarded cell may have a
fallback label). The marginal is pushed by the exact same decoding. -/
noncomputable section
open scoped Classical ENNReal Topology
open Finset Filter MeasureTheory Response.SATGraph Response.ER
namespace Response.SATModel.ReverseReport

variable {A J : Type} [Fintype A] (f : A → J)

def fibreWeight (p : A → ℝ) (j : J) : ℝ :=
  ∑ a ∈ univ.filter (fun a => f a = j), p a

theorem fibre_total (q : SimplexRow A) (s : Finset J) :
    ∑ j ∈ s, fibreWeight f q.val j ≤ 1 := by
  simp only [fibreWeight,sum_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum ?_) (le_of_eq q.property.2)
  intro a _
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact q.property.1 a

def decodedRow (q : SimplexRow A) : CompactPosterior J :=
  ⟨fun j => ⟨fibreWeight f q.val j, sum_nonneg (fun a _ => q.property.1 a),
    by simpa only [sum_singleton] using fibre_total f q {j}⟩, fibre_total f q⟩

theorem decodedRow_continuous : Continuous (decodedRow f) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  apply Continuous.subtype_mk
  exact continuous_finsetSum _ (fun a _ => SimplexRow.continuous_at a)

variable [Countable J]

def decodedLaw (v : ProbabilityMeasure (SimplexRow A)) : ProbabilityMeasure (CompactPosterior J) :=
  ⟨Measure.map (decodedRow f) (v : Measure _),
   (Measure.isProbabilityMeasure_map_iff (decodedRow_continuous f).measurable.aemeasurable).2
      inferInstance⟩

theorem decoded_bary (v : ReportLaw A) (p : Probe.Law A) (h : ReportLaw.Bary p v)
    (c : Bool) (j : J) :
    posteriorBarycentre (decodedLaw f (v c) : Measure _) j = ENNReal.ofReal (fibreWeight f p.w j) := by
  have hm : Measurable (fun q => (compactPosteriorCoeff j q : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp (compactPosteriorCoeff j).continuous.measurable
  unfold posteriorBarycentre
  rw [decodedLaw, ProbabilityMeasure.coe_mk, lintegral_map hm (decodedRow_continuous f).measurable]
  change (∫⁻ q : SimplexRow A, ENNReal.ofReal (fibreWeight f q.val j) ∂(v c : Measure (SimplexRow A))) = _
  have hi (a : A) : Integrable (fun q : SimplexRow A => q.val a) (v c : Measure _) :=
    (SimplexRow.continuous_at a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold fibreWeight
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum (univ.filter (fun a => f a = j)) (fun a _ => hi a))
    (Eventually.of_forall fun q => sum_nonneg (fun a _ => q.property.1 a))]
  simp only [integral_finsetSum _ (fun a _ => hi a), h c]

#print axioms decoded_bary
end Response.SATModel.ReverseReport
