module

public import TrueFourCycleEffectiveSignedPrefixPhysical
public import Mathlib.Topology.Algebra.Module.Star
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Matrix Finset
open scoped BigOperators Interval
noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [StarRing A] [StarModule ℝ A] [ContinuousStar A]

theorem effective_ordered_dyson_star (a : ℝ) (F f : ℝ→A)
    (hF : Continuous F) (hf : Continuous f) (k : ℕ) (t : ℝ) :
    star (orderedLinkDyson true a F f k t) =
      orderedLinkDyson false a (fun t=>star (F t)) (fun t=>star (f t)) k t := by
  let L : A →L[ℝ] A := (starL' ℝ).toContinuousLinearMap
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    let g := orderedLinkDyson true a F f k
    have hg := orderedLinkDyson_continuous true a F f hF hf k
    have hInt : IntervalIntegrable (fun t=> -(g t*F t)) volume a t :=
      (hg.mul hF).neg.intervalIntegrable a t
    change L (∫ u in a..t,-(g u*F u)) = _
    rw [←L.intervalIntegral_comp_comm hInt]
    change (∫ u in a..t,star (-(g u*F u))) =
      ∫ u in a..t,-(star (F u)*orderedLinkDyson false a (fun t=>star (F t)) (fun t=>star (f t)) k u)
    simp_rw [star_neg,StarMul.star_mul,show ∀ u,star (g u) =
      orderedLinkDyson false a (fun t=>star (F t)) (fun t=>star (f t)) k u from ih]

theorem effective_ordered_evolution_star (a : ℝ) (F : ℝ→A) (hF : Continuous F)
    {C : ℝ} (hC : 0≤C) (hFb : ∀ t, ‖F t‖≤C) (t : ℝ) :
    star (effectiveOrderedEvolution true a F t) =
      effectiveOrderedEvolution false a (fun t=>star (F t)) t := by
  let L : A →L[ℝ] A := (starL' ℝ).toContinuousLinearMap
  change L (∑' k,orderedLinkDyson true a F (fun _=>1) k t) = _
  rw [L.map_tsum (effective_ordered_dyson_summable true a F hF hC hFb t)]
  unfold effectiveOrderedEvolution
  congr 1
  funext k
  change star (orderedLinkDyson true a F (fun _=>1) k t) = _
  simpa only [star_one] using effective_ordered_dyson_star a F (fun _=>1) hF continuous_const k t

#print axioms effective_ordered_evolution_star
end
end JSP960.TrueFourCycle

