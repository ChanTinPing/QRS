module

public import ERHistoryDepth
public import Response.ER.Branch
@[expose] public section

/-! The truncated excess recursion on scalar probability laws.
The cutoff is part of the update and the normalization is exact. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro
open scoped Classical ENNReal

variable {k : ℕ} {d : ℝ} (hk : 2 ≤ k) (hd : 0 < d) (l : ℕ)

def clipped (P : ER.Law) : ER.Law := by
  let Q : Macro.Z l → Measure UnitInterval := fun j =>
    ENNReal.ofReal ((tag hd l).w j) • (listLaw P j.val).map (@message k hk j.val)
  refine ⟨Measure.sum Q,⟨?_⟩⟩
  have one (j : Macro.Z l) : (Q j) Set.univ = ENNReal.ofReal ((tag hd l).w j) := by
    have pr : IsProbabilityMeasure (listLaw P j.val) := by unfold listLaw; infer_instance
    simp [Q,Measure.map_apply (continuous_message hk _).measurable MeasurableSet.univ]
  rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (tag hd l).nonneg i),Probe.Law.total,
    ENNReal.ofReal_one]

theorem clipped_read (P : ER.Law) {f : UnitInterval → ℝ} (cf : Continuous f) :
    (∫ t, f t ∂(clipped hk hd l P).toMeasure) =
      avg (tag hd l) (fun j => ∫ u, f (message hk u) ∂listLaw P j.val) := by
  have int : Integrable f (clipped hk hd l P).toMeasure :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold clipped at int
  simp only [ProbabilityMeasure.coe_mk] at int
  have h := (hasSum_integral_measure int).tsum_eq
  rw [tsum_fintype] at h
  refine h.symm.trans ?_
  rw [avg]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal ((tag hd l).nonneg i),
    integral_map_of_stronglyMeasurable (continuous_message hk i.val).measurable cf.stronglyMeasurable]
  rfl

theorem clipped_cont : Continuous (clipped hk hd l) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  simp_rw [clipped_read hk hd l _ f.continuous]
  unfold avg
  apply continuous_finsetSum
  intro j _
  have h : Continuous (fun P : ER.Law => ProbabilityMeasure.pi
      (α := fun _ : Fin j.val => UnitInterval) (fun _ => P)) :=
    ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id)
  exact continuous_const.mul ((ProbabilityMeasure.continuous_integral
    (BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk _
      (f.continuous.comp (continuous_message hk j.val))))).comp h)

theorem clipped_sum (P : ER.Law) {f : UnitInterval → ℝ} (cf : Continuous f) :
    (∫ t, f t ∂(clipped hk hd l P).toMeasure) =
      (∑ j ∈ range (l+1), poissonMass d j *
        ∫ u, f (message hk u) ∂listLaw P j) / normalizer d l := by
  rw [clipped_read hk hd l P cf,avg,← Fin.sum_univ_eq_sum_range,sum_div]
  exact sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _

theorem fixed_clipped {P : ER.Law} (he : clipped hk hd l P = P) : Fixed hk hd P l := by
  intro f cf
  exact (clipped_read hk hd l P cf).symm.trans (by rw [he])

#print axioms clipped_cont
end Response.ERLower.WordKernel
