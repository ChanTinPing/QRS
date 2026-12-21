module

public import Response.SATSign.FaceHighGridRound
public import Response.SATSign.FaceHighGrid
@[expose] public section

namespace Response.SATSign
open Set Finset
open WarningGrid (ratio_floor ratio_ceil)

/-- Lower integer power carrier for z/B, with absolute scale D. -/
def majorantPowLo (D B z : ℕ) : ℕ→ℕ
  | 0 => D
  | j+1 => majorantPowLo D B z j*z/B

def majorantPowHi (D B z j : ℕ) : ℕ := min D (majorantPowLo D B z j+j)

theorem majorantPow_box {D B z : ℕ} (hD : 0<D) (hB : 0<B) (hz : z≤B) (j : ℕ) :
    (majorantPowLo D B z j:ℝ)/D≤((z:ℝ)/B)^j ∧
      ((z:ℝ)/B)^j≤(majorantPowHi D B z j:ℝ)/D := by
  have hD' : 0<(D:ℝ) := by exact_mod_cast hD
  have hB' : 0<(B:ℝ) := by exact_mod_cast hB
  have hp : (z:ℝ)/B∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hB').2 (by exact_mod_cast hz)⟩
  suffices h : ∀ j : ℕ, (majorantPowLo D B z j:ℝ) ≤ (D:ℝ)*((z:ℝ)/B)^j ∧
    (D:ℝ)*((z:ℝ)/B)^j≤(majorantPowLo D B z j:ℝ)+(j:ℝ) by
    refine ⟨(div_le_iff₀ hD').2 (by rw [mul_comm]; exact (h j).1),?_⟩
    apply (le_div_iff₀ hD').2
    rw [mul_comm,majorantPowHi,Nat.cast_min,le_min_iff,Nat.cast_add]
    exact ⟨mul_le_of_le_one_right hD'.le (pow_le_one₀ hp.1 hp.2),(h j).2⟩
  intro j
  induction j with
  | zero => simp [majorantPowLo]
  | succ j ih =>
    have hf := ratio_floor (n:=majorantPowLo D B z j*z) hB
    push_cast at hf
    rw [mul_div_assoc] at hf
    have hlo := mul_le_mul_of_nonneg_right ih.1 hp.1
    have hhi := mul_le_mul_of_nonneg_right ih.2 hp.1
    rw [add_mul] at hhi
    have hj : (j:ℝ)*((z:ℝ)/B)≤j := mul_le_of_le_one_right (by positivity) hp.2
    constructor
    · rw [majorantPowLo,pow_succ,←mul_assoc]
      exact hf.1.trans hlo
    · rw [majorantPowLo,pow_succ,←mul_assoc,Nat.cast_succ]
      linarith only [hf.2,hhi,hj]

/-- The ceiling recurrence for (1−(i/m)²)^j. -/
def majorantInnerHi (U m i : ℕ) : ℕ→ℕ
  | 0 => U
  | j+1 => (majorantInnerHi U m i j*(m*m-i*i)+m*m-1)/(m*m)

theorem majorantInner_le {U m i : ℕ} (hU : 0<U) (hm : 0<m) (hi : i≤m) (j : ℕ) :
    (1-((i:ℝ)/m)^2)^j≤(majorantInnerHi U m i j:ℝ)/U := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hU' : 0<(U:ℝ) := by exact_mod_cast hU
  have hi' : (i:ℝ)≤m := by exact_mod_cast hi
  have hIi : i*i≤m*m := Nat.mul_le_mul hi hi
  have hq : (1-((i:ℝ)/m)^2)=(↑(m*m-i*i):ℝ)/(↑(m*m):ℝ) := by
    rw [Nat.cast_sub hIi]
    push_cast
    field_simp [hm'.ne']
  have hq' : 0≤1-((i:ℝ)/m)^2 := by rw [hq]; positivity
  induction j with
  | zero =>
    rw [pow_zero,majorantInnerHi,div_self hU'.ne']
  | succ j ih =>
    have hf := ratio_ceil (n:=majorantInnerHi U m i j*(m*m-i*i)) (k:=m*m) (Nat.mul_pos hm hm)
    rw [Nat.cast_mul,mul_div_assoc,←hq] at hf
    have H := mul_le_mul_of_nonneg_right ((le_div_iff₀ hU').1 ih) hq'
    rw [mul_right_comm] at H
    rw [pow_succ,majorantInnerHi]
    exact (le_div_iff₀ hU').2 (H.trans hf)

theorem majorantSqrt_first {R z r : ℝ} (hR : 0≤R) (hz : z≤1) (hr : 0<r)
    (h : r^2≤1-z) : highPressure R z≤R/r := by
  have hsr : r≤Real.sqrt (1-z) := (Real.le_sqrt hr.le (sub_nonneg.2 hz)).2 h
  exact div_le_div_of_nonneg_left hR hr hsr

theorem majorantSqrt_second {R z r : ℝ} (hR : 0≤R) (hz : z≤1) (hr : 0≤r)
    (h : r^2≤1-z) : R/(1+Real.sqrt (1-z))≤R/(1+r) := by
  have hsr : r≤Real.sqrt (1-z) := (Real.le_sqrt hr (sub_nonneg.2 hz)).2 h
  exact div_le_div_of_nonneg_left hR (by linarith) (add_le_add_right hsr _)

#print axioms majorantPow_box
#print axioms majorantInner_le
end Response.SATSign
