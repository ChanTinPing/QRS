module

public import CriticalQuerySupercriticalMaskedStarMass
public import CriticalQueryTrueResidualForestBinomialSandwichTail
public import CriticalQueryTrueResidualForestAbsenceExponential
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section

theorem native_binomial_mass_total (N : ℕ) (q : ℝ) :
    ∑ j∈range (N+1),forestBinomialMass N q j=1 := by
  simpa only [zero_mul,Real.exp_zero,mul_one,sub_self,mul_zero,add_zero,one_pow] using
    forest_binomial_mass_mgf N q 0

theorem native_binomial_small_tail (N d : ℕ) (q : ℝ) (hd : d≤N+1) :
    nativeBinomialTail N d q=1-∑ j∈range d,forestBinomialMass N q j := by
  unfold nativeBinomialTail
  let R := range (N+1)
  let A := R.filter (fun j=>d≤j)
  have ha : A ∪ range d = R := by
    ext j
    simp only [A,R,mem_union,mem_filter,mem_range]
    omega
  have hd' : Disjoint A (range d) := by
    apply disjoint_left.mpr
    intro j hj h
    exact (not_lt_of_ge (mem_filter.mp hj).2) (mem_range.mp h)
  have h := sum_union (f:=fun j=>forestBinomialMass N q j) hd'
  rw [ha,native_binomial_mass_total] at h
  change ∑ j∈A,forestBinomialMass N q j=_
  linarith only [h]

theorem native_binomial_tail_two_explicit (N : ℕ) (q : ℝ) (h : 1≤N) :
    nativeBinomialTail N 2 q=1-((1-q)^N+N*q*(1-q)^(N-1)) := by
  rw [native_binomial_small_tail N 2 q (by omega)]
  simp only [sum_range_succ,sum_range_zero,zero_add,forestBinomialMass,Nat.choose_zero_right,Nat.choose_one_right,
    pow_zero,pow_one,Nat.sub_zero,Nat.cast_one,one_mul]

theorem native_binomial_tail_three_explicit (N : ℕ) (q : ℝ) (h : 2≤N) :
    nativeBinomialTail N 3 q=1-((1-q)^N+N*q*(1-q)^(N-1)+(N.choose 2:ℝ)*q^2*(1-q)^(N-2)) := by
  rw [native_binomial_small_tail N 3 q (by omega)]
  simp only [sum_range_succ,sum_range_zero,zero_add,forestBinomialMass,Nat.choose_zero_right,Nat.choose_one_right,
    pow_zero,pow_one,Nat.sub_zero,Nat.cast_one,one_mul]

theorem native_zero_edge_exp_bounds (N : ℕ) (q : ℝ) (hq : q<1) :
    Real.exp (-(N:ℝ)*q/(1-q))≤(1-q)^N ∧ (1-q)^N≤Real.exp (-(N:ℝ)*q) := by
  have h := forest_absence_product_exponential (univ : Finset (Fin N)) (fun _=>q) (fun _ _=>hq)
  simp only [sum_const,nsmul_eq_mul,prod_const,card_univ,Fintype.card_fin] at h
  have he : -(N:ℝ)*q/(1-q)= -((N:ℝ)*q)-(N:ℝ)*(q^2/(1-q)) := by
    field_simp [show 1-q≠0 by linarith only [hq]]
    ring
  rw [he]
  simpa only [neg_mul] using h

#print axioms native_binomial_tail_three_explicit
#print axioms native_zero_edge_exp_bounds
end
end JSP960.CriticalQuery.FixedSample

