module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section

private theorem effective_proxy_half_factorial_parity_sum
    (A : Finset ℕ) (r : ℕ) (hr : ∀ j∈A,j%2=r)
    {z : ℝ} (hz : 1≤z) (d : ℕ) (hd : ∀ j∈A,d≤j/2) :
    (∑ j∈A,z^j/((j/2).factorial:ℝ))≤
      z*Real.exp (2*z^2)/(2:ℝ)^d := by
  classical
  let f (k : ℕ) := z*((z^2)^k/(k.factorial:ℝ))
  have hInj : Set.InjOn (fun j : ℕ=>j/2) ↑A := by
    intro i hi j hj h
    change i/2=j/2 at h
    have h₁ := hr i hi
    have h₂ := hr j hj
    omega
  have hz0 : 0≤z := by linarith
  calc
    _ ≤ ∑ j∈A,f (j/2) := by
      apply sum_le_sum
      intro j _
      have hj : j≤2*(j/2)+1 := by omega
      have hp := pow_le_pow_right₀ hz hj
      rw [pow_succ,pow_mul] at hp
      unfold f
      exact (div_le_div_of_nonneg_right hp (by positivity)).trans_eq (by ring)
    _ = ∑ k∈A.image (fun j=>j/2),f k := (sum_image hInj).symm
    _ ≤ ∑ k∈A.image (fun j=>j/2),z*((2*z^2)^k/(k.factorial:ℝ))/(2:ℝ)^d := by
      apply sum_le_sum
      intro k hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      have hp : (2:ℝ)^d≤(2:ℝ)^(j/2) := pow_le_pow_right₀ (by norm_num) (hd j hj)
      unfold f
      apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^d)).2
      have H := mul_le_mul_of_nonneg_left hp
        (show 0≤z*((z^2)^(j/2)/((j/2).factorial:ℝ)) by positivity)
      refine H.trans_eq ?_
      rw [mul_pow]
      ring
    _ ≤ _ := by
      simp_rw [←sum_div,←mul_sum]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hz0) (by positivity)
      rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial (2*z^2)).sum_le_tsum _
        (fun k _=>div_nonneg (pow_nonneg (by positivity) _) (by positivity))

/-- Positive discard for any finite native length roster. The
two parity classes use disjoint injections into h=⌊L/2⌋. A large
constant times log² N is sufficient for an arbitrary power tail. -/
theorem effective_proxy_half_factorial_tail (A : Finset ℕ)
    {z : ℝ} (hz : 1≤z) (d : ℕ) (hd : ∀ j∈A,d≤j/2) :
    (∑ j∈A,z^j/((j/2).factorial:ℝ))≤2*z*Real.exp (2*z^2)/(2:ℝ)^d := by
  classical
  let even := A.filter (fun j=>j%2=0)
  let odd := A.filter (fun j=>¬j%2=0)
  have H := sum_filter_add_sum_filter_not A (fun j=>j%2=0)
    (fun j=>z^j/((j/2).factorial:ℝ))
  change (∑ j∈even,_)+(∑ j∈odd,_)=_ at H
  rw [←H]
  have he : ∀ j∈even,j%2=0 := fun _ hj=>(mem_filter.mp hj).2
  have ho : ∀ j∈odd,j%2=1 := by
    intro j hj
    have h := (mem_filter.mp hj).2
    omega
  exact (add_le_add
      (effective_proxy_half_factorial_parity_sum even 0 he hz d
        (fun j hj=>hd j (mem_filter.mp hj).1))
      (effective_proxy_half_factorial_parity_sum odd 1 ho hz d
        (fun j hj=>hd j (mem_filter.mp hj).1))).trans_eq (by ring)

#print axioms effective_proxy_half_factorial_tail
end
end JSP960.TrueFourCycle
