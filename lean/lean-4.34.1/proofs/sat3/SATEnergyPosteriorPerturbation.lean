module

public import Response.SATGraph.Transcript
@[expose] public section

/-!
# Real finite posterior perturbation without denominator bounds

Compare two generating prior/kernel pairs on the same finite latent
symbol and report alphabets. Conditional posterior changes are averaged
under the **first** actual report mass. A zero-mass report for either
experiment is allowed, with the existing Bayesian fallback. This is the
finite weighted-L1 accounting used by the paper before countable
cutoffs and relative-entropy tails.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.SATGraph

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem posterior_cell_weight (p : Probe.Law X) (K : X → Probe.Law Y) (x : X) (y : Y) :
    (mix p K).w y * (posterior p K y).w x = p.w x*(K x).w y := by
  have h := posterior_avg p K y (fun z => if z = x then (1:ℝ) else 0)
  simpa only [Probe.avg,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h

theorem weighted_posterior_row_l1 (p q : Probe.Law X) {r s : ℝ} (hr : 0 ≤ r) :
    r*(∑ x, |p.w x-q.w x|) ≤ 2*(∑ x, |r*p.w x-s*q.w x|) := by
  have hdiff : |s-r| ≤ ∑ x, |r*p.w x-s*q.w x| := by
    rw [abs_sub_comm]
    have he : r-s = ∑ x, (r*p.w x-s*q.w x) := by
      rw [sum_sub_distrib,← mul_sum,← mul_sum,p.total,q.total,mul_one,mul_one]
    rw [he]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ x, (|r*p.w x-s*q.w x|+|s-r| * q.w x) := by
      refine Finset.sum_le_sum (fun x _ => ?_)
      calc
        r*|p.w x-q.w x| = |r*(p.w x-q.w x)| := by rw [abs_mul,abs_of_nonneg hr]
        _ = |(r*p.w x-s*q.w x)+(s-r)*q.w x| := by congr 1; ring
        _ ≤ |r*p.w x-s*q.w x|+|s-r| * q.w x :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_of_nonneg (q.nonneg x)])
    _ = (∑ x, |r*p.w x-s*q.w x|)+|s-r| := by
      rw [sum_add_distrib,← mul_sum,q.total,mul_one]
    _ ≤ 2*(∑ x, |r*p.w x-s*q.w x|) := by
      rw [two_mul]
      exact add_le_add le_rfl hdiff

/-- Genuine finite joint-law perturbation: the right side is the entrywise
L1 distance of the two actual joint experiments, not a maximum error on
rare reports or an assumption about their null conditionals. -/
theorem actual_reweighted_posteriors_l1 (p p' : Probe.Law X) (K K' : X → Probe.Law Y) :
    (∑ y, (mix p K).w y * ∑ x, |(posterior p K y).w x-(posterior p' K' y).w x|) ≤
      2*(∑ y, ∑ x, |p.w x * (K x).w y - p'.w x * (K' x).w y|) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun y _ => ?_)
  have h := weighted_posterior_row_l1 (posterior p K y) (posterior p' K' y) ((mix p K).nonneg y)
    (s := (mix p' K').w y)
  simpa only [posterior_cell_weight] using h

#print axioms posterior_cell_weight
#print axioms weighted_posterior_row_l1
#print axioms actual_reweighted_posteriors_l1
end Response.SATModel.EnergyBridge
