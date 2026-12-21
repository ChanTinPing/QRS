module

public import TrueFourCycleEffectiveSignedResourceProxyPositiveMarkRoster
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set
open scoped Classical BigOperators
noncomputable section

/-- Once k+l calls share an underlying L-edge physical path, the
independent-product correction pays every duplicate read as a full
rate D⁻¹, but counts the common positive edge only once. With D≥2
all possible positive overlaps have normalized total at most 2/D. -/
theorem effective_proxy_duplicate_length_bill
    {D : ℝ} (hD : 2≤D) (N : ℕ) :
    (∑ j∈Finset.range N,(D⁻¹)^(j+1))≤2/D := by
  have hD0 : 0<D := by linarith
  let y := D⁻¹
  have hy : 0≤y := by positivity
  have hhalf : y≤(1:ℝ)/2 := by
    simpa [y,one_div] using (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hD)
  have hS (n : ℕ) : (∑ j∈Finset.range n,y^(j+1))≤2*y*(1-y^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      refine (add_le_add_right ih _).trans ?_
      rw [pow_succ y n]
      have hp : 0≤y^n := pow_nonneg hy _
      have hx : 0≤y^n*y*(1-2*y) := mul_nonneg (mul_nonneg hp hy) (by linarith)
      nlinarith only [hx]
  refine (hS N).trans ?_
  calc
    _ ≤ 2*y*1 := mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg hy _)) (by positivity)
    _ = _ := by simp [y,div_eq_mul_inv]

theorem effective_proxy_duplicate_product_roster
    {F : Type*} (N : ℕ) (roster : ℕ→Finset F) (f : ℕ→F→ℝ)
    {D A : ℝ} (hD : 2≤D) (hA : 0≤A)
    (h : ∀ j∈Finset.range N, (∑ z∈roster j, |f j z|)≤A*(D⁻¹)^(j+1)) :
    |∑ j∈Finset.range N,∑ z∈roster j,f j z|≤A*(2/D) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j∈Finset.range N,A*(D⁻¹)^(j+1) :=
      Finset.sum_le_sum (fun j hj=>(Finset.abs_sum_le_sum_abs _ _).trans (h j hj))
    _ = A*(∑ j∈Finset.range N,(D⁻¹)^(j+1)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (effective_proxy_duplicate_length_bill hD N) hA

#print axioms effective_proxy_duplicate_product_roster
end
end JSP960.TrueFourCycle

