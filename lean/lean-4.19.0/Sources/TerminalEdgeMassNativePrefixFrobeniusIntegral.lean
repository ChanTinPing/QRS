module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

theorem degree_gate_scalar_integral_square (s : ℝ) (hs : 0≤s)
    (f : ℝ→ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..s,f t)^2≤s*(∫ t in (0:ℝ)..s,(f t)^2) := by
  rcases hs.eq_or_lt with h0|h0
  · simp [←h0]
  · let M := ∫ t in (0:ℝ)..s,f t
    have H : 0≤∫ t in (0:ℝ)..s,(s*f t-M)^2 :=
      integral_nonneg_of_forall h0.le (fun _=>sq_nonneg _)
    have hh (t : ℝ) : (s*f t-M)^2=s^2*(f t)^2-(2*s*M)*f t+M^2 := by ring
    simp_rw [hh] at H
    erw [integral_add (((continuous_const.mul (hf.pow 2)).sub (continuous_const.mul hf)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),integral_sub
      ((continuous_const.mul (hf.pow 2)).intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
    change 0≤s^2*(∫ t in (0:ℝ)..s,(f t)^2)-(2*s*M)*M+s*M^2 at H
    change M^2≤s*(∫ t in (0:ℝ)..s,(f t)^2)
    apply le_of_mul_le_mul_left (a:=s) _ h0
    nlinarith only [H]

theorem degree_gate_frobenius_integral {α : Type*} (A : Finset α) (s : ℝ) (hs : 0≤s)
    (f : α→ℝ→ℝ) (hf : ∀ i∈A,Continuous (f i)) :
    (∑ i∈A,(∫ t in (0:ℝ)..s,f i t)^2)≤s*(∫ t in (0:ℝ)..s,∑ i∈A,(f i t)^2) := by
  refine (sum_le_sum fun i hi=>degree_gate_scalar_integral_square s hs (f i) (hf i hi)).trans_eq ?_
  rw [←mul_sum,intervalIntegral.integral_finsetSum]
  exact fun i hi=>((hf i hi).pow 2).intervalIntegrable _ _

#print axioms degree_gate_frobenius_integral
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
