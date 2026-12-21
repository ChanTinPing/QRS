module

public import TrueFourCycleIndependentOffFreshActualShortExclusions
public import TrueFourCycleEffectiveLinkMixing
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix MeasureTheory Set JSP960.TrueFourCycle
open scoped Classical BigOperators Matrix
noncomputable section
variable {I : Type*} [Fintype I]

/-- A short local signed field uses the original exact rooted
coefficients. The semigroup is bounded only after the common
trunk has been summed with signs. -/
theorem off_fresh_short_local_field_integral_bound
    (S P : ℝ) (hS : 0≤S) (hP : 0≤P) (M : ℕ)
    (K : ℝ→Matrix I I ℝ) (g : ℕ→I→ℝ)
    (hK : ∀ u∈Icc 0 S,∀ j,columnAbs (K u) j≤P)
    (hCont : ∀ i j,Continuous (fun u=>K u i j)) :
    (∑ i, |∫ u in (0:ℝ)..S,∑ j,K u i j*(∑ m∈range M,(-u)^m*g m j)|)≤
      P*S*(∑ m∈range M,S^m*(∑ j,|g m j|)) := by
  let f (i : I) (u : ℝ) := ∑ j,K u i j*(∑ m∈range M,(-u)^m*g m j)
  let B := ∑ m∈range M,S^m*(∑ j,|g m j|)
  have hContF (i : I) : Continuous (f i) := by
    apply continuous_finset_sum
    intro j _
    refine (hCont i j).mul ?_
    apply continuous_finset_sum
    intro m _
    fun_prop
  have hPt (u : ℝ) (hu : u∈Icc 0 S) : (∑ i,|f i u|)≤P*B := by
    have hg (j : I) : |∑ m∈range M,(-u)^m*g m j|≤∑ m∈range M,S^m*|g m j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun m _=>?_))
      rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg hu.1]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.1 hu.2 m) (abs_nonneg _)
    calc
      _ ≤ ∑ i,∑ j,|K u i j| * |∑ m∈range M,(-u)^m*g m j| := by
        apply Finset.sum_le_sum
        intro i _
        unfold f
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
          (fun j=>K u i j*(∑ m∈range M,(-u)^m*g m j)) Finset.univ
      _ = ∑ j,columnAbs (K u) j*|∑ m∈range M,(-u)^m*g m j| := by
        rw [Finset.sum_comm]
        simp only [columnAbs,Finset.sum_mul]
      _ ≤ ∑ j,P*(∑ m∈range M,S^m*|g m j|) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul (hK u hu j) (hg j) (abs_nonneg _) hP
      _ = P*B := by
        unfold B
        rw [←Finset.mul_sum,Finset.sum_comm]
        simp only [Finset.mul_sum]
  change (∑ i,|∫ u in (0:ℝ)..S,f i u|)≤_
  refine (Finset.sum_le_sum (fun i _=>intervalIntegral.abs_integral_le_integral_abs hS)).trans ?_
  rw [←intervalIntegral.integral_finset_sum (fun i _=>(hContF i).abs.intervalIntegrable _ _)]
  refine (intervalIntegral.integral_mono_on hS
    ((continuous_finset_sum _ (fun i _=>(hContF i).abs)).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) hPt).trans_eq ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

#print axioms off_fresh_short_local_field_integral_bound
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
