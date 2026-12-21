module

public import SATEnergyDilationSeries
@[expose] public section

/-!
# The other positive series in the true squared-field derivative

The ordinary contribution `z(1-z)/((1-t)(1-t*z)^2)` is a positive
convolution. Its cumulative coefficient is exactly the partial sum of
monomials minus its last weighted monomial. This also proves the
simple inverse-moment tail domination without a numerical endpoint.
-/
noncomputable section
open scoped BigOperators
open Finset
namespace Response.SATModel.EnergyBridge

def ordinaryCumulative (j : ℕ) (z : ℝ) :=
  (1-z)*∑ i∈range (j+1),((i:ℝ)+1)*z^(i+1)

theorem ordinaryCumulative_closed (j : ℕ) (z : ℝ) :
    ordinaryCumulative j z = (∑ i∈range (j+1),z^(i+1))-((j:ℝ)+1)*z^(j+2) := by
  induction j with
  | zero => norm_num [ordinaryCumulative]; ring
  | succ j ih =>
    unfold ordinaryCumulative at *
    have hs : (∑ i∈range (j+1+1),z^(i+1))=(∑ i∈range (j+1),z^(i+1))+z^(j+1+1) := sum_range_succ ..
    rw [sum_range_succ,mul_add,ih,hs]
    simp only [Nat.cast_succ,pow_succ]
    ring

theorem ordinaryCumulative_nonneg (j : ℕ) {z : ℝ} (hz : z∈Set.Icc 0 1) :
    0≤ordinaryCumulative j z :=
  mul_nonneg (sub_nonneg.mpr hz.2) (sum_nonneg
    (fun _ _ => mul_nonneg (by positivity) (pow_nonneg hz.1 _)))

theorem ordinary_cumulative_series {z t : ℝ} (hz : z∈Set.Icc 0 1) (ht : t∈Set.Ico 0 1) :
    HasSum (fun j => t^j*ordinaryCumulative j z) ((1/(1-t))*(z*(1-z)/(1-t*z)^2)) := by
  have htz : ‖t*z‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1 hz.1)]
    exact (mul_le_of_le_one_right ht.1 hz.2).trans_lt ht.2
  have ht' : ‖t‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2
  have hA := hasSum_choose_mul_geometric_of_norm_lt_one 1 htz
  have hB := hasSum_geometric_of_norm_lt_one ht'
  have hNorm : Summable (fun (n : ℕ) ↦ ‖((n+1).choose 1:ℝ)*(t*z)^n‖) := by
    refine hA.summable.congr ?_
    intro n
    exact (Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg ht.1 hz.1) _))).symm
  have h := hasSum_sum_range_mul_of_summable_norm' hNorm hA.summable
    (summable_norm_geometric_of_norm_lt_one ht') hB.summable
  rw [hA.tsum_eq,hB.tsum_eq] at h
  convert h.mul_left (z*(1-z)) using 1
  · ext j
    unfold ordinaryCumulative
    rw [mul_left_comm (t^j) (1-z),Finset.mul_sum]
    simp only [Nat.choose_one_right,Nat.cast_succ,pow_succ]
    have he (i : ℕ) (hi : i∈range (j+1)) :
        t^j*((↑i+1)*(z^i*z))=z*((↑i+1)*(t*z)^i*t^(j-i)) := by
      rw [mul_pow,show t^j=t^i*t^(j-i) by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]]
      ring
    rw [sum_congr rfl (fun i hi => he i hi),← mul_sum]
    ring
  · norm_num
    ring

#print axioms ordinaryCumulative_closed
#print axioms ordinary_cumulative_series
end Response.SATModel.EnergyBridge
