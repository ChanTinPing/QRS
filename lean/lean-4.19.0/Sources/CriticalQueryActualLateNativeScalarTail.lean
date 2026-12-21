module

public import CriticalQueryActualLateNativeIntegerCash
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Asymptotics Predictable JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

def nativeLateChildCap (n : ℕ) (M : ℝ) : ℕ := ⌈(M+3)*Real.log (n:ℝ)⌉₊

theorem native_interval_threshold_eq (b K ℓ : ℝ) (hK : 0<K) (hℓ : 0≤ℓ) :
    intervalThreshold b 1 K ℓ=4*b*√(ℓ*K) := by
  unfold intervalThreshold
  rw [one_mul,mul_one,Real.sqrt_div hℓ,Real.sqrt_mul hℓ]
  have h : Real.sqrt K≠0 := (Real.sqrt_pos.mpr hK).ne'
  have h' : K/Real.sqrt K=Real.sqrt K := by
    apply (div_eq_iff h).mpr
    rw [←pow_two,Real.sq_sqrt hK.le]
  calc
    _=4*b*Real.sqrt ℓ*(K/Real.sqrt K) := by ring
    _=_ := by rw [h']; ring

theorem native_late_cap_subpower_and_tail (M σ : ℝ) (hM : 0≤M) (hσ : 0<σ) :
    ∀ᶠ n : ℕ in atTop,
      0<nativeLateChildCap n M ∧ (nativeLateChildCap n M:ℝ)≤(n:ℝ)^σ ∧
      ∀ r p : ℝ, 1≤r → r≤2*√(n:ℝ) → 0≤p → r*p≤4 →
        Real.exp (r*p*(Real.exp 1-1)-(nativeLateChildCap n M:ℝ))≤(n:ℝ)^(-M) ∧
        r*Real.exp (r*p*(Real.exp 1-1)-(nativeLateChildCap n M:ℝ))≤(n:ℝ)^(-M) := by
  have hCast := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hm3 : 0<M+3 := by linarith
  have hlog := hCast.eventually ((isLittleO_log_rpow_atTop hσ).bound
    (show 0<(1/(2*(M+3)):ℝ) by positivity))
  have hLarge := (tendsto_rpow_atTop hσ).comp hCast
  have hAbs := eventual_const_rpow_absorption (c:=Real.exp (4*(Real.exp 1-1)))
    (show -M-3 < -M-2 by linarith)
  filter_upwards [eventually_ge_atTop (3:ℕ),hlog,hLarge.eventually_ge_atTop (2:ℝ),hAbs] with n hn hlog hLarge hAbs
  let N := (n:ℝ)
  let C := nativeLateChildCap n M
  have hN : 1<N := by
    change (1:ℝ)<(n:ℝ)
    exact_mod_cast (show 1<n by omega)
  have hN0 : 0<N := zero_lt_one.trans hN
  have hN2 : 2≤N := by
    change (2:ℝ)≤(n:ℝ)
    exact_mod_cast (show 2≤n by omega)
  have hcl : (M+3)*Real.log N≤(C:ℝ) := Nat.le_ceil _
  have hcl0 : 0<(M+3)*Real.log N := mul_pos hm3 (Real.log_pos hN)
  have hC : 0<C := by exact_mod_cast (hcl0.trans_le hcl)
  have hLog : (M+3)*Real.log N≤N^σ/2 := by
    change ‖Real.log N‖≤(1/(2*(M+3)))*‖N^σ‖ at hlog
    rw [Real.norm_of_nonneg (Real.log_nonneg hN.le),Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _)] at hlog
    have h := mul_le_mul_of_nonneg_left hlog hm3.le
    exact h.trans_eq (by field_simp; ring)
  have hC' : (C:ℝ)≤N^σ := by
    have h := Nat.ceil_lt_add_one hcl0.le
    change (C:ℝ)<(M+3)*Real.log N+1 at h
    change 2≤N^σ at hLarge
    linarith only [h,hLog,hLarge]
  refine ⟨hC,hC',?_⟩
  intro r p hr hrUp _ hrp
  let T := Real.exp (r*p*(Real.exp 1-1)-(C:ℝ))
  have hExp : 0≤Real.exp 1-1 := sub_nonneg.mpr (by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num))
  have hTail : T≤N^(-M-2) := by
    have h := Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_right hrp hExp) hcl)
    have hJ : Real.exp (4*(Real.exp 1-1)-(M+3)*Real.log N)=
      Real.exp (4*(Real.exp 1-1))*N^(-M-3) := by
      rw [Real.exp_sub,div_eq_mul_inv,mul_comm (M+3) (Real.log N),←Real.rpow_def_of_pos hN0]
      rw [←Real.rpow_neg hN0.le]
      congr 2
      ring
    exact h.trans (hJ.trans_le hAbs)
  have hTN : r*T≤N^(-M) := by
    have hs : √N≤N := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) hN0.le).mp
      rw [Real.sq_sqrt hN0.le]
      nlinarith only [mul_le_mul_of_nonneg_right hN.le hN0.le]
    have hrN : r≤N^2 := by
      have h := mul_le_mul hN2 hs (Real.sqrt_nonneg _) hN0.le
      nlinarith only [h,hrUp]
    have hh := mul_le_mul hrN hTail (Real.exp_pos _).le (sq_nonneg N)
    exact hh.trans_eq (by rw [←Real.rpow_two,←Real.rpow_add hN0]; congr 1; ring)
  exact ⟨hTail.trans (Real.rpow_le_rpow_of_exponent_le hN.le (by linarith)),hTN⟩

#print axioms native_late_cap_subpower_and_tail
end
end JSP960.CriticalQuery.FixedSample
