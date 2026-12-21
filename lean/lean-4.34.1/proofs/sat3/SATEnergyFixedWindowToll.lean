module

public import SATEnergyFixedWindowVBlock
@[expose] public section

/-! Freeze just the conjunctions: conditional on those pulses, the
price of every child is computed under its own two-history fibre.
The genuine incoming warning itself is not resampled. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest


abbrev fibreV (p : WholeHalf) (r : MarkedPath) (c : PhysicalClauseIndex p) :=
  ProbabilityTheory.cond (rawOneClauseHistory p c) (clauseBitEvent (pulses p r c))
def tollV {k : ℕ} (P : RootGate) (T : Fin k → Cyl) (s q : Bool) (p : WholeHalf)
    (r : MarkedPath) :=
  rankMean (sizes p false) fun j =>
    if rootAccept k P (wordV s q p r j) then
      ∏ c, (∫ x, valueV T s q p r j c x ∂fibreV p r c)
    else 0
theorem childValue_b (t : Cyl) (s b : Bool) (p : WholeHalf) (c : PhysicalClauseIndex p)
    (u : Letter) : childValue t s b p c u ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => (testPair_b _ _).1),?_⟩
  have hm : Measurable (childTest t s b p c u) :=
    (childTest_m t s b p c).comp (measurable_const.prodMk measurable_id)
  have hu := integral_mono (bounded (ν:=pairSeed) hm (fun z => testPair_b _ _))
    (integrable_const (1:ℝ)) (fun z => (testPair_b _ _).2)
  simpa [childValue] using hu

theorem pulse_toll {k : ℕ} (P : RootGate) (T : Fin k → Cyl) (s q : Bool) :
    ∀ᵐ p ∂wholeBareLaw, ∀ᵐ r ∂halfFullKernel p,
      finiteReadMean (halfFullKernel p) (pulses p)
        (fun u => integralVar (.openWord k P T) (s,q,p,u)) (pulses p r) ≤
        tollV P T s q p r := by
  filter_upwards [pulse_product,halfMatched_ae] with p hp hh
  filter_upwards [hp,hh] with r hr hhr
  let K := ProbabilityTheory.cond (halfFullKernel p) (pulses p ⁻¹' {pulses p r})
  let L := probeMeasure (Probe.uniform (Slot p))
  let v := valueV T s q p r
  let g := fun j => rootAccept k P (wordV s q p r j)
  let F : MarkedPath → Slot p → ℝ := fun u j => if g j then
    ∏ c, v j c (decodeActualClauseReports p u c) else 0
  have hm (j c) : Measurable (v j c) := childValue_m _ _ _ _ _
  have hb (j c x) : v j c x ∈ Icc (0:ℝ) 1 := childValue_b _ _ _ _ _ _
  have hi : Integrable (Function.uncurry F) (K.prod L) := by
    apply bounded
    · apply measurable_from_prod_countable_left
      intro j
      unfold Function.uncurry F
      by_cases hg : g j=true
      · simp only [ite_eq_left hg]
        exact Finset.measurable_prod _ fun c _ =>
          (hm j c).comp ((measurable_pi_apply c).comp (decodeActualClauseReports_measurable p))
      simp only [ite_eq_right hg]; exact measurable_const
    · intro x
      unfold Function.uncurry F
      split
      · exact ⟨Finset.prod_nonneg (fun _ _ => (hb _ _ _).1),
          Finset.prod_le_one₀ (fun _ _ => (hb _ _ _).1) (fun _ _ => (hb _ _ _).2)⟩
      simp
  have ha : Integrable (fun u => integralVar (.openWord k P T) (s,q,p,u)) K :=
    bounded ((intVar_m _).comp (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))) (fun _ => intVar_b _ _)
  rw [finiteReadMean_eq_integral_cond]
  refine (integral_mono_ae ha hi.integral_prod_left ?_).trans_eq ?_
  · have hu : ∀ᵐ u ∂K,pulses p u=pulses p r :=
      ProbabilityTheory.ae_cond_mem ((measurableSet_singleton _).preimage (pulses_m p))
    have hh' : ∀ᵐ u ∂K,matchedHalfCondition (p,u) :=
      ProbabilityTheory.cond_absolutelyContinuous.ae_le hh
    filter_upwards [hu,hh'] with u he hhu
    have hw : rootWarning u=rootWarning r := Bool.eq_iff_iff.mpr (by
      rw [pulse_root hhu,pulse_root hhr,he])
    refine (rank_le P T s q p u).trans_eq ?_
    change rankMean _ _ = rankMean _ (F u)
    apply congrArg
    funext j
    simp only [sumV,F,g,v,valueV,wordV_congr he hw,issue_eq he]
  · change (∫ u,∫ j,F u j ∂L ∂K) = _
    rw [integral_integral_swap hi]
    apply integral_congr_ae
    filter_upwards with j
    change (∫ u,F u j ∂K) = if g j then ∏ c, (∫ x,v j c x ∂fibreV p r c) else 0
    unfold F
    by_cases hg : g j=true
    · simp only [ite_eq_left hg]
      let H := fun z : PhysicalClauseIndex p → Letter => ∏ c,v j c (z c)
      have hH : Measurable H := Finset.measurable_prod _ fun c _ =>
        (hm j c).comp (measurable_pi_apply c)
      change (∫ u,H (decodeActualClauseReports p u) ∂K) = _
      rw [← integral_map (decodeActualClauseReports_measurable p).aemeasurable hH.aestronglyMeasurable]
      change Measure.map (decodeActualClauseReports p) K=Measure.pi (fibreV p r) at hr
      rw [hr]
      exact integral_fintype_prod_eq_prod (v j)
    simp only [ite_eq_right hg,integral_zero]

#print axioms pulse_toll
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
