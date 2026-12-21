module

public import CriticalQueryTrueResidualForestRetainedCycleExact
public import Mathlib.Algebra.Order.Ring.Pow
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

private theorem forest_retained_desc_prod (N : ℕ) :
    ∀ k,N.descFactorial k=∏ i∈range k,(N-i) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.descFactorial,prod_range_succ,ih,mul_comm]

theorem forest_retention_relative_bounds (N k s : ℕ) (hk0 : 0<k) (hs : s≤k) (hk : k≤N) :
    ((k:ℝ)/N)^s*(1-(s:ℝ)^2/k)≤
      ((k.descFactorial s:ℕ):ℝ)/(N.descFactorial s:ℝ) ∧
    ((k.descFactorial s:ℕ):ℝ)/(N.descFactorial s:ℝ)≤((k:ℝ)/N)^s := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk0
  have hN : 0<(N:ℝ) := by exact_mod_cast hk0.trans_le hk
  have hR : (k:ℝ)≤N := by exact_mod_cast hk
  have hs' : (s:ℝ)≤k := by exact_mod_cast hs
  let q := (k:ℝ)/N
  let L := ((k:ℝ)-s)/N
  let f := fun i : ℕ=>((k-i:ℕ):ℝ)/((N-i:ℕ):ℝ)
  have hq : 0≤q := by unfold q; positivity
  have hL : 0≤L := div_nonneg (sub_nonneg.mpr hs') hN.le
  have he : ((k.descFactorial s:ℕ):ℝ)/(N.descFactorial s:ℝ)=∏ i∈range s,f i := by
    rw [forest_retained_desc_prod,forest_retained_desc_prod,Nat.cast_prod,Nat.cast_prod,prod_div_distrib]
  have hEach (i : ℕ) (hi : i∈range s) : L≤f i ∧ f i≤q := by
    have hi' := mem_range.mp hi
    have hik : (i:ℝ)≤k := by exact_mod_cast hi'.le.trans hs
    have hii : (i:ℝ)≤s := by exact_mod_cast hi'.le
    have hiN : 0<(N:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi'.trans_le (hs.trans hk))
    unfold f L q
    rw [Nat.cast_sub (hi'.le.trans hs),Nat.cast_sub (hi'.le.trans (hs.trans hk))]
    constructor
    · exact div_le_div₀ (sub_nonneg.mpr hik) (by linarith) hiN (by linarith)
    · apply (div_le_div_iff₀ hiN hN).mpr
      nlinarith only [mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ (i:ℝ)) (sub_nonneg.mpr hR)]
  have hB : 1-(s:ℝ)^2/k≤(1-(s:ℝ)/k)^s := by
    have hh : (s:ℝ)/k≤1 := (div_le_iff₀ hk').mpr (by simpa only [one_mul] using hs')
    have h := one_add_mul_le_pow (show (-2:ℝ)≤ -((s:ℝ)/k) by linarith) s
    convert h using 1; ring
  have hEq : L=q*(1-(s:ℝ)/k) := by unfold L q; field_simp [hk'.ne',hN.ne']; ring
  rw [he]
  constructor
  · calc
      _ ≤ L^s := by
        rw [hEq,mul_pow]
        exact mul_le_mul_of_nonneg_left hB (pow_nonneg hq _)
      _ ≤ _ := by
        simpa only [prod_const,card_range] using
          (prod_le_prod (s:=range s) (f:=fun _=>L) (g:=f)
            (fun _ _=>hL) (fun i hi=>(hEach i hi).1))
  · simpa only [prod_const,card_range] using
      (prod_le_prod (s:=range s) (f:=f) (g:=fun _=>q)
        (fun _ _=>by unfold f; positivity) (fun i hi=>(hEach i hi).2))

end
end JSP960.CriticalQuery.FixedSample

