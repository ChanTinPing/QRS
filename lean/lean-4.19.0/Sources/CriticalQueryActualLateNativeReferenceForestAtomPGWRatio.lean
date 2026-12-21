module

public import CriticalQueryActualLateNativeReferenceForestAtomLiteral0795
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

def referencePGWWeight (r s : ℕ) (μ I : ℝ) : ℝ :=
  μ^s/(r.descFactorial s:ℝ)*Real.exp (-μ*(s:ℝ)-I)

def referencePGWBaseWeight (s : ℕ) (q c I : ℝ) : ℝ :=
  q^s*Real.exp (-c*(s:ℝ)-I)

set_option maxHeartbeats 400000 in
theorem reference_pgw_weight_ratio (r s : ℕ) (q μ I J : ℝ)
    (hs : s<r) (hq : 0<q) (hμ : 0≤μ) (hc : (r:ℝ)*q≤1) :
    let c := (r:ℝ)*q
    let e := (s:ℝ)*(|μ-c| *(1-c)/c + (μ/c)*(s:ℝ)/((r:ℝ)-s)) + |I-J|
    referencePGWWeight r s μ J ≤ referencePGWBaseWeight s q c I * Real.exp e := by
  dsimp only
  let c := (r:ℝ)*q
  have hr : 0<(r:ℝ) := by exact_mod_cast (zero_le s).trans_lt hs
  have hrs : 0<(r:ℝ)-s := sub_pos.mpr (by exact_mod_cast hs)
  have hc0 : 0<c := mul_pos hr hq
  have hf : ((r:ℝ)-s)^s ≤ (r.descFactorial s:ℝ) := by
    have hNat : (r-s)^s ≤ r.descFactorial s :=
      (Nat.pow_le_pow_left (by omega : r-s ≤ r+1-s) _).trans (Nat.pow_sub_le_descFactorial r s)
    rw [←Nat.cast_sub hs.le]
    exact_mod_cast hNat
  let x := μ/c * ((r:ℝ)/((r:ℝ)-s))
  have hx0 : 0≤x := by dsimp [x]; positivity
  have hx : μ/((r:ℝ)-s) = q*x := by
    dsimp [x,c]
    field_simp
    ring
  have hpow : μ^s/(r.descFactorial s:ℝ) ≤ q^s * Real.exp ((s:ℝ)*(x-1)) := by
    refine (div_le_div_of_nonneg_left (pow_nonneg hμ _) (pow_pos hrs _) hf).trans ?_
    rw [←div_pow,hx,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hx0 (by linarith only [Real.add_one_le_exp (x-1)]) _
  have hShift : x-1-(μ-c) = (μ-c)*(1-c)/c + (μ/c)*(s:ℝ)/((r:ℝ)-s) := by
    dsimp only [x]
    field_simp [hc0.ne',hrs.ne']
    ring
  have hE : ((s:ℝ)*(x-1))+(-μ*(s:ℝ)-J) ≤
      (-c*(s:ℝ)-I)+((s:ℝ)*(|μ-c| *(1-c)/c + (μ/c)*(s:ℝ)/((r:ℝ)-s))+|I-J|) := by
    have hA := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self (μ-c)) (sub_nonneg.mpr hc)) hc0.le
    have hB := mul_le_mul_of_nonneg_left
      (add_le_add_right hA ((μ/c)*(s:ℝ)/((r:ℝ)-s))) (Nat.cast_nonneg s)
    rw [←hShift] at hB
    nlinarith only [hB,le_abs_self (I-J)]
  unfold referencePGWWeight referencePGWBaseWeight
  calc
    _ ≤ (q^s * Real.exp ((s:ℝ)*(x-1))) * Real.exp (-μ*(s:ℝ)-J) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ ≤ _ := by
      simp only [mul_assoc,←Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (pow_nonneg hq.le _)

#print axioms reference_pgw_weight_ratio
end
end JSP960.CriticalQuery.FixedSample
