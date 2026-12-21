module

public import BookJointSurvivalIntegerPadded
@[expose] public section

/-! A concrete nonempty shared-cut width envelope and raw-depth choice.
The lower proof's actual accepted index is unchanged. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.CodegreeAsymptotic Filter
open scoped Topology

noncomputable def sharedUpperTheta : ℝ := 1/2000
noncomputable def sharedUpperRoots (c : ℝ) (n : ℕ) : ℕ := 4*tipCount c n
noncomputable def sharedUpperHalfDepth (n : ℕ) : ℕ := ⌈(n:ℝ)^sharedUpperTheta⌉₊
noncomputable def sharedUpperDepth (n : ℕ) : ℕ := 2*sharedUpperHalfDepth n
noncomputable def sharedUpperRows (n : ℕ) : ℕ := ⌈2*lowerCommonD n⌉₊
def sharedUpperCandidates (n : ℕ) : ℕ := n^3

theorem shared_upper_root_envelope {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (sharedUpperRoots c n+1:ℝ) ≤ 5*Real.log n := by
  have hLog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop (1:ℝ)
  have hh := (tipCount_div_log hc).eventually_lt_const (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hh,hLog] with n hp hl
  change (1:ℝ) ≤ Real.log (n:ℝ) at hl
  have hn : 0 < Real.log (n:ℝ) := by linarith
  have h := (div_lt_iff₀ hn).mp hp
  unfold sharedUpperRoots
  push_cast
  linarith

theorem shared_upper_roots_small_power {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (sharedUpperRoots c n+1:ℝ) ≤ (n:ℝ)^sharedUpperTheta := by
  have hs : 0 < sharedUpperTheta := by norm_num [sharedUpperTheta]
  have ht := ((log_nat_pow_div_rpow_zero 1 hs).const_mul 5)
  simp only [pow_one,mul_zero] at ht
  have hh := ht.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  filter_upwards [hh,eventually_ge_atTop (1:ℕ),shared_upper_root_envelope hc] with n hn hN hR
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp := Real.rpow_pos_of_pos hn' sharedUpperTheta
  have he : 5*Real.log (n:ℝ) ≤ (n:ℝ)^sharedUpperTheta := by
    have hh : (5*Real.log (n:ℝ))/(n:ℝ)^sharedUpperTheta < 1 := by
      rwa [mul_div_assoc]
    simpa only [one_mul] using ((div_lt_iff₀ hp).mp hh).le
  exact hR.trans he

theorem shared_upper_depth_corridor :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^sharedUpperTheta ≤ sharedUpperHalfDepth n ∧
      (sharedUpperDepth n+1:ℝ) ≤ 5*(n:ℝ)^sharedUpperTheta := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n mn
  have hN : (1:ℝ) ≤ n := by exact_mod_cast mn
  have ht : 0 ≤ sharedUpperTheta := by norm_num [sharedUpperTheta]
  have hl : 1 ≤ (n:ℝ)^sharedUpperTheta := Real.one_le_rpow hN ht
  refine ⟨Nat.le_ceil _,?_⟩
  have hNN : (0:ℝ) ≤ (n:ℝ)^sharedUpperTheta := zero_le_one.trans hl
  have hh := Nat.ceil_lt_add_one hNN
  unfold sharedUpperDepth sharedUpperHalfDepth
  push_cast
  linarith

theorem cut_width_bounds_a4 (r D : ℕ) :
    (bookSupportCap r 4 D:ℝ) ≤ 100*(r+1:ℝ)*(D+1:ℝ) ∧
    codeWidth r 4 D ≤ 100*(r+1:ℝ)*(D+1:ℝ) := by
  unfold bookSupportCap codeWidth
  push_cast
  have hn := Nat.cast_nonneg (α := ℝ) r
  have hd := Nat.cast_nonneg (α := ℝ) D
  constructor <;> nlinarith only [hn,hd,mul_nonneg hn hd]

theorem shared_upper_support_and_width {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      (bookSupportCap (sharedUpperRoots c n) 4 (sharedUpperDepth n):ℝ) ≤ (n:ℝ)^(1/500:ℝ) ∧
      codeWidth (sharedUpperRoots c n) 4 (sharedUpperDepth n) ≤ (n:ℝ)^(1/500:ℝ) := by
  have hAbs := eventual_const_rpow_absorption (c := 500) (a := 2*sharedUpperTheta)
    (b := (1/500:ℝ)) (by norm_num [sharedUpperTheta])
  filter_upwards [hAbs,shared_upper_roots_small_power hc,shared_upper_depth_corridor,
    eventually_ge_atTop (1:ℕ)] with n ha hr hd hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let r := sharedUpperRoots c n
  let D := sharedUpperDepth n
  have hb : 100*(r+1:ℝ)*(D+1:ℝ) ≤ 500*(n:ℝ)^(2*sharedUpperTheta) := by
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 100)) hd.2
      (by positivity) (by positivity)
    have he : (100*(n:ℝ)^sharedUpperTheta)*(5*(n:ℝ)^sharedUpperTheta) =
       500*(n:ℝ)^(2*sharedUpperTheta) := by
      rw [show 2*sharedUpperTheta = sharedUpperTheta+sharedUpperTheta by ring,Real.rpow_add hn']
      ring
    exact hh.trans_eq he
  exact ⟨(cut_width_bounds_a4 r D).1.trans (hb.trans ha),(cut_width_bounds_a4 r D).2.trans (hb.trans ha)⟩

theorem shared_upper_raw_rows :
    ∀ᶠ n : ℕ in atTop, (3*(sharedUpperRows n:ℝ))^2 ≤ (sharedUpperHalfDepth n+1:ℝ)/2 := by
  have hAbs := eventual_const_rpow_absorption (c := 2592) (a := 4*sharedCutEta) (b := sharedUpperTheta)
    (by norm_num [sharedUpperTheta,sharedCutEta])
  have hEta0 : 0 ≤ sharedCutEta := sharedCutEta_lower_admissible.1.le
  have hEta1 : sharedCutEta ≤ 1/2 := by norm_num [sharedCutEta]
  filter_upwards [hAbs,shared_upper_depth_corridor,eventually_ge_atTop (12:ℕ)] with n ha hs hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨_,_,hD,hD'⟩ := integer_cut_polynomial_corridor hEta0 hEta1 hn
  have hD₁ : 1 ≤ lowerCommonD n := (Real.one_le_rpow hn₁ (by positivity)).trans hD
  have hB : (sharedUpperRows n:ℝ) ≤ 3*lowerCommonD n := by
    unfold sharedUpperRows
    have hd := Nat.ceil_lt_add_one (show 0 ≤ 2*lowerCommonD n by positivity)
    linarith
  have hBw : 3*(sharedUpperRows n:ℝ) ≤ 36*((n:ℝ)^sharedCutEta)^2 := by
    have H := mul_le_mul_of_nonneg_left (hB.trans (show 3*lowerCommonD n ≤
      3*(4*((n:ℝ)^sharedCutEta)^2) from mul_le_mul_of_nonneg_left hD' (by norm_num))) (by norm_num : (0:ℝ) ≤ 3)
    exact H.trans_eq (by ring)
  have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ 3*(sharedUpperRows n:ℝ)) hBw 2
  have hEq : (36*((n:ℝ)^sharedCutEta)^2)^2 = 1296*(n:ℝ)^(4*sharedCutEta) := by
    rw [mul_pow,←pow_mul,←Real.rpow_mul_natCast hn'.le]
    norm_num
    rw [mul_comm]
  rw [hEq] at hSq
  linarith only [hSq,ha,hs.1]

end JSP960.BookJointSurvival.Timeline

