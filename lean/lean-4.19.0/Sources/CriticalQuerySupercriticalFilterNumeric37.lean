module

public import CriticalQuerySupercriticalFilterBinomialExplicit
public import CriticalQuerySupercriticalFilterExpConstants
public import CriticalQuerySupercriticalOneRoundTFBudget
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section

set_option maxHeartbeats 4500000 in
theorem native_one_round_37_mean_margins
    (k : ℕ) (q : ℝ) (hk : 100000≤k) (hq : 0<q)
    (hLo : (3699/1000:ℝ)≤(k:ℝ)*q) (hHi : (k:ℝ)*q≤3701/1000) :
    nativeOneRoundVertexMean k 3 q≤(717/1000:ℝ)*k ∧
    (1440/1000:ℝ)*k≤nativeOneRoundEdgeMean k 3 q := by
  have hkR : (100000:ℝ)≤k := by exact_mod_cast hk
  have hk0 : 0≤(k:ℝ) := Nat.cast_nonneg _
  have hqSmall : q≤(1/10000:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hkR hq.le
    linarith only [hh,hHi]
  have hq1 : q<1 := hqSmall.trans_lt (by norm_num)
  have hPos : 0<1-q := sub_pos.mpr hq1
  have hLam (i : ℕ) (hi : i≤3) : (3698/1000:ℝ)≤((k-i:ℕ):ℝ)*q ∧
      ((k-i:ℕ):ℝ)*q≤(3701/1000:ℝ) := by
    have hiK : i≤k := by omega
    rw [Nat.cast_sub hiK,sub_mul]
    have hiR : (i:ℝ)≤3 := by exact_mod_cast hi
    have hProd := mul_le_mul hiR hqSmall hq.le (show (0:ℝ)≤3 by norm_num)
    have hNon : 0≤(i:ℝ)*q := by positivity
    constructor <;> linarith only [hProd,hLo,hHi,hNon]
  have hRange (i : ℕ) (hi : i≤3) : (246/10000:ℝ)≤(1-q)^(k-i) ∧
      (1-q)^(k-i)≤249/10000 := by
    obtain ⟨hl,hu⟩ := hLam i hi
    have hBound := native_zero_edge_exp_bounds (k-i) q hq1
    have hU : ((k-i:ℕ):ℝ)*q/(1-q)≤(3702/1000:ℝ) := by
      apply (div_le_iff₀ hPos).mpr
      linarith only [hu,hqSmall]
    exact ⟨native_filter_short_exp_interval.1.trans
      ((Real.exp_le_exp.mpr (by rw [neg_mul,neg_div]; exact neg_le_neg hU)).trans hBound.1),
      hBound.2.trans ((Real.exp_le_exp.mpr (by linarith only [hl])).trans
        native_filter_short_exp_interval.2)⟩
  have hTail3 : nativeBinomialTail (k-1) 3 q≤(717/1000:ℝ) := by
    rw [native_binomial_tail_three_explicit _ q (by omega),
      show k-1-1=k-2 by omega,show k-1-2=k-3 by omega,Nat.cast_choose_two]
    have hLam₁ := (hLam 1 (by norm_num)).1
    have hLam₂ := (hLam 2 (by norm_num)).1
    have hA := (hRange 1 (by norm_num)).1
    have hB := mul_le_mul hLam₁ (hRange 2 (by norm_num)).1 (by norm_num : (0:ℝ)≤246/10000)
      (by positivity : (0:ℝ)≤((k-1:ℕ):ℝ)*q)
    have hC := mul_le_mul hLam₁ hLam₂ (by norm_num : (0:ℝ)≤3698/1000)
      (by positivity : (0:ℝ)≤((k-1:ℕ):ℝ)*q)
    have hD := mul_le_mul (div_le_div_of_nonneg_right hC (by norm_num : (0:ℝ)≤2))
      (hRange 3 (by norm_num)).1 (by norm_num : (0:ℝ)≤246/10000)
      (by positivity : (0:ℝ)≤(((k-1:ℕ):ℝ)*q)*(((k-2:ℕ):ℝ)*q)/2)
    have he : ((k-1:ℕ):ℝ)*(((k-1:ℕ):ℝ)-1)/2*q^2=
        (((k-1:ℕ):ℝ)*q)*(((k-2:ℕ):ℝ)*q)/2 := by
      rw [Nat.cast_sub (show 1≤k by omega),Nat.cast_sub (show 2≤k by omega)]
      push_cast
      ring
    rw [he]
    norm_num at hB hD
    linarith only [hA,hB,hD]
  have hTail2 : (8829/10000:ℝ)≤nativeBinomialTail (k-2) 2 q := by
    rw [native_binomial_tail_two_explicit _ q (by omega),show k-2-1=k-3 by omega]
    have hA := (hRange 2 (by norm_num)).2
    have hB := mul_le_mul (hLam 2 (by norm_num)).2 (hRange 3 (by norm_num)).2
      (by positivity : (0:ℝ)≤(1-q)^(k-3)) (by norm_num : (0:ℝ)≤3701/1000)
    norm_num at hB
    linarith only [hA,hB]
  constructor
  · unfold nativeOneRoundVertexMean
    rw [mul_comm (717/1000:ℝ)]
    exact mul_le_mul_of_nonneg_left hTail3 hk0
  · unfold nativeOneRoundEdgeMean
    rw [Nat.cast_choose_two]
    have hLam₁ := (hLam 1 (by norm_num)).1
    rw [Nat.cast_sub (show 1≤k by omega),Nat.cast_one] at hLam₁
    have hQ := mul_le_mul (div_le_div_of_nonneg_right hLam₁ (by norm_num : (0:ℝ)≤2))
      (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8829/10000) hTail2 2) (by positivity)
      (by
        have hh : (0:ℝ)≤((k:ℝ)-1)*q := by linarith only [hLam₁]
        exact div_nonneg hh (by norm_num))
    have hNum : (1440/1000:ℝ)≤((k:ℝ)-1)*q/2*(nativeBinomialTail (k-2) 2 q)^2 := by
      norm_num at hQ
      linarith only [hQ]
    have hFinal := mul_le_mul_of_nonneg_left hNum hk0
    convert hFinal using 1 <;> ring

#print axioms native_one_round_37_mean_margins
end
end JSP960.CriticalQuery.FixedSample

