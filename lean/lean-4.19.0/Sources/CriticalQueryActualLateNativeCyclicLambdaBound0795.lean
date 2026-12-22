module

public import CriticalQueryActualLateNativeCyclicPerronPacket
public import CriticalQueryActualLateNativeCyclicPacketConditionRates
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Filter
open scoped Topology Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_split_cyclic_lambda_bound (R : ℝ) (hR : 1≤R) (M : ℕ) (hM : (M:ℝ)≤2*R^(21/100:ℝ)) :
    let L := ⌈R^(21/200:ℝ)⌉₊
    ((L+1:ℕ):ℝ)+(M+1:ℕ)/(L+1:ℝ)≤6*R^(11/100:ℝ) := by
  intro L
  let x := R^(21/200:ℝ)
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hx1 : 1≤x := Real.one_le_rpow hR (by norm_num)
  have x2 : x^2=R^(21/100:ℝ) := by unfold x; rw [←Real.rpow_mul_natCast hR0.le]; norm_num
  have hL₀ : x≤(L:ℝ) := Nat.le_ceil _
  have hL₁ : ((L+1:ℕ):ℝ)≤3*x := by
    rw [Nat.cast_add,Nat.cast_one]
    have h := Nat.ceil_lt_add_one (show 0≤x by positivity)
    change (L:ℝ)<x+1 at h
    linarith only [h,hx1]
  have hM' : ((M+1:ℕ):ℝ)≤3*x^2 := by
    rw [Nat.cast_add,Nat.cast_one]
    rw [←x2] at hM
    nlinarith only [hM,hx1,sq_nonneg (x-1)]
  have hR' : ((M+1:ℕ):ℝ)/(L+1:ℝ)≤3*x := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hLpos : x≤(L:ℝ)+1 := by linarith only [hL₀]
    have h := mul_le_mul_of_nonneg_left hLpos (show 0≤3*x by positivity)
    nlinarith only [hM',h]
  have hxU : x≤R^(11/100:ℝ) := Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  linarith only [hL₁,hR',hxU]

theorem native_cyclic_catalogue_square_sum (G : SimpleGraph V) (K : Finset ℕ)
    (r : ℕ) (hK : ∀l∈K,3≤l)
    (hq : (r:ℝ)/Fintype.card V≤1) :
    let q := (r:ℝ)/Fintype.card V
    let a := forestCoreNativeActivity G K r
    ∑ C,(a C)^2≤q^3*(∑ C,a C) := by
  intro q a
  rw [mul_sum]
  apply sum_le_sum
  intro C _
  by_cases hC : C∈forestCoreCatalogLengths G K
  · unfold a forestCoreNativeActivity
    rw [ite_eq_left hC]
    change (q^C.card)^2≤q^3*q^C.card
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hq (hK _ (mem_filter.mp hC).2.1))
      (by positivity)
  · unfold a forestCoreNativeActivity
    rw [ite_eq_right hC]
    simp

theorem native_cyclic_planted_site_rate (r : ℕ) (hr : r≤Fintype.card V) (K : Finset V) :
    ((r-K.card:ℕ):ℝ)/((univ : Finset V)\K).card≤(r:ℝ)/Fintype.card V := by
  by_cases hrK : K.card<r
  · have hK := hrK.trans_le hr
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub hK.le,Nat.cast_sub hrK.le]
    exact native_planted_quota_rate_not_increased _ _ _ (Nat.cast_nonneg _) (Nat.cast_lt.mpr hK) (Nat.cast_le.mpr hr)
  · simp only [Nat.sub_eq_zero_of_le (le_of_not_gt hrK),Nat.cast_zero,zero_div]
    positivity

#print axioms native_split_cyclic_lambda_bound
end
end JSP960.CriticalQuery.FixedSample

