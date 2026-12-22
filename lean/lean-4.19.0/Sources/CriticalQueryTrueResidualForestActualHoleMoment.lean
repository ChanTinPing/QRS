module

public import CriticalQueryTrueResidualForestActualHoleAdaptive
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

private lemma forest_descProduct (n : ℕ) : ∀ k, n.descFactorial k = ∏ i∈range k,(n-i) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.descFactorial,prod_range_succ,ih,mul_comm]

theorem forest_hypergeom_avoid_product (N b k : ℕ) (hk : k≤N-b) :
    (((N-b).choose k:ℕ):ℝ)/(N.choose k:ℝ) =
      ∏ i∈range k,(1-(b:ℝ)/((N:ℝ)-i)) := by
  by_cases hk0 : k=0
  · subst k
    simp
  have hb : b≤N := by omega
  have hf : (k.factorial:ℝ)≠0 := by exact_mod_cast k.factorial_ne_zero
  calc
    _ = (((N-b).descFactorial k:ℕ):ℝ)/(N.descFactorial k:ℝ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      exact (mul_div_mul_left _ _ hf).symm
    _ = ∏ i∈range k,(((N-b-i:ℕ):ℝ)/((N-i:ℕ):ℝ)) := by
      rw [forest_descProduct,forest_descProduct,Nat.cast_prod,Nat.cast_prod,prod_div_distrib]
    _ = _ := by
      apply prod_congr rfl
      intro i hi
      have hiN : i<N := by have := mem_range.mp hi; omega
      have hib : i≤N-b := (Nat.le_of_lt (mem_range.mp hi)).trans hk
      have hpos : 0<(N:ℝ)-i := sub_pos.mpr (by exact_mod_cast hiN)
      rw [Nat.cast_sub hib,Nat.cast_sub hb,Nat.cast_sub hiN.le]
      field_simp [hpos.ne']
      ring

lemma forest_hypergeom_log_atom (x : ℝ) (hx : 0≤x) (hx2 : x≤1/2) :
    |Real.log (1-x)+x|≤2*x^2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x:=x) (by rw [abs_of_nonneg hx]; linarith) 1
  simp only [sum_range_one,Nat.cast_zero,zero_add,pow_one,div_one,abs_of_nonneg hx] at h
  norm_num at h
  rw [add_comm] at h
  refine h.trans ?_
  apply (div_le_iff₀ (by linarith : 0<1-x)).mpr
  nlinarith only [mul_nonneg (show 0≤1-2*x by linarith) (sq_nonneg x)]

/-- At the sparse-hole scale the exact no-hit probability has relative
logarithmic precision, rather than an additive iid approximation. -/
theorem forest_hypergeom_avoid_log (N b k : ℕ) (hk : k<N) (hb : 2*b≤N-k) :
    |Real.log ((((N-b).choose k:ℕ):ℝ)/(N.choose k:ℝ)) + (k:ℝ)*b/N|≤
      (k:ℝ)*(2*((b:ℝ)/((N:ℝ)-k))^2 + ((b:ℝ)*k)/((N:ℝ)*((N:ℝ)-k))) := by
  let D := (N:ℝ)-k
  let u := (b:ℝ)/D
  let x (i : ℕ) := (b:ℝ)/((N:ℝ)-i)
  have hD : 0<D := sub_pos.mpr (by exact_mod_cast hk)
  have hN : (0:ℝ)<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hu : 0≤u := div_nonneg (Nat.cast_nonneg _) hD.le
  have hu2 : u≤1/2 := by
    apply (div_le_iff₀ hD).mpr
    have h : (2:ℝ)*(b:ℝ)≤((N-k:ℕ):ℝ) := by exact_mod_cast hb
    rw [Nat.cast_sub hk.le] at h
    change _≤(1/2:ℝ)*D
    dsimp [D]
    linarith
  have hx (i : ℕ) (hi : i∈range k) : 0≤x i ∧ x i≤u := by
    have h : (i:ℝ)≤k := by exact_mod_cast (Nat.le_of_lt (mem_range.mp hi))
    have hh : D≤(N:ℝ)-i := by dsimp [D]; linarith
    exact ⟨div_nonneg (Nat.cast_nonneg _) (hD.le.trans hh),div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD hh⟩
  rw [forest_hypergeom_avoid_product N b k (by omega),Real.log_prod (s:=range k) (f:=fun i=>1-x i) (fun i hi=>by
    have hxx := (hx i hi).2.trans hu2
    linarith : ∀ i∈range k, (1-x i)≠0)]
  change |(∑ i∈range k,Real.log (1-x i))+(k:ℝ)*b/N|≤_
  have hconst : (k:ℝ)*b/N=∑ _∈range k,(b:ℝ)/N := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_assoc]
  rw [hconst,←sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _∈range k,(2*u^2+((b:ℝ)*k)/((N:ℝ)*D)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hx0,hxu⟩ := hx i hi
      have hAtoms := forest_hypergeom_log_atom (x i) hx0 (hxu.trans hu2)
      have hAbs : |(b:ℝ)/N-x i|≤((b:ℝ)*k)/((N:ℝ)*D) := by
        have hii : (i:ℝ)≤k := by exact_mod_cast (Nat.le_of_lt (mem_range.mp hi))
        have hDen : D≤(N:ℝ)-i := by dsimp [D]; linarith
        have hPos : 0<(N:ℝ)-i := hD.trans_le hDen
        have hOrder : (b:ℝ)/N≤x i := by
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hPos (by linarith [(show (0:ℝ)≤(i:ℝ) from Nat.cast_nonneg _)])
        rw [abs_of_nonpos (sub_nonpos.mpr hOrder),neg_sub]
        have he : x i-(b:ℝ)/N=((b:ℝ)*i)/((N:ℝ)*((N:ℝ)-i)) := by
          unfold x
          field_simp [hPos.ne',hN.ne']
          ring
        rw [he]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hii (Nat.cast_nonneg _))
          (mul_pos hN hD) (mul_le_mul_of_nonneg_left hDen hN.le)
      rw [show Real.log (1-x i)+(b:ℝ)/N=
        (Real.log (1-x i)+x i)+((b:ℝ)/N-x i) by ring]
      exact (abs_add_le _ _).trans (add_le_add (hAtoms.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxu 2) (by norm_num))) hAbs)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

end
end JSP960.CriticalQuery.FixedSample

