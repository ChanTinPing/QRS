module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section

/-! A positive reference description bounds entropy without
assuming entropy is integrable. For actual Poisson shape alphabets
the reference is built recursively with geometric length codes;
only the expected true code length must be paid. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory
namespace Response.SATModel.ReverseReport

def countableInformation (q : ℝ≥0∞) : ℝ≥0∞ := q*ENNReal.ofReal (-Real.log q.toReal)

theorem countableInformation_le_reference {p q : ℝ≥0∞}
    (hp : p≤1) (hq : q≤1) (hq₀ : q≠0) :
    countableInformation p≤p*ENNReal.ofReal (-Real.log q.toReal)+q := by
  by_cases h : p=0
  · simp [h,countableInformation]
  have hpF : p≠∞ := (hp.trans_lt ENNReal.one_lt_top).ne
  have hqF : q≠∞ := (hq.trans_lt ENNReal.one_lt_top).ne
  have hpR : 0<p.toReal := ENNReal.toReal_pos h hpF
  have hqR : 0<q.toReal := ENNReal.toReal_pos hq₀ hqF
  have hp1 : p.toReal≤1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp
  have hq1 : q.toReal≤1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hq
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hqR hpR)) hpR.le
  rw [Real.log_div hqR.ne' hpR.ne'] at hl
  simp_rw [mul_sub,mul_one] at hl
  rw [mul_div_cancel₀ _ hpR.ne'] at hl
  have hr : p.toReal*(-Real.log p.toReal) ≤ p.toReal*(-Real.log q.toReal)+q.toReal := by
    linarith only [hl,hpR.le]
  have hN : 0≤p.toReal*(-Real.log q.toReal) :=
    mul_nonneg hpR.le (neg_nonneg.mpr (Real.log_nonpos hqR.le hq1))
  have hR := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_add hN hqR.le, ENNReal.ofReal_mul hpR.le,ENNReal.ofReal_mul hpR.le,
    ENNReal.ofReal_toReal hpF,ENNReal.ofReal_toReal hqF] at hR
  exact hR

def referenceBinaryLength (l : ℕ) : ℝ≥0∞ := (1/2)^l

theorem referenceBinaryLength_nonzero (l : ℕ) : referenceBinaryLength l≠0 :=
  pow_ne_zero _ (by norm_num)

theorem referenceBinaryLength_le_one (l : ℕ) : referenceBinaryLength l≤1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem referenceBinaryLength_log (l : ℕ) :
    ENNReal.ofReal (-Real.log (referenceBinaryLength l).toReal)=l*ENNReal.ofReal (Real.log 2) := by
  have he : (referenceBinaryLength l).toReal=((1/2:ℝ)^l) := by
    unfold referenceBinaryLength
    rw [ENNReal.toReal_pow,ENNReal.toReal_div]
    norm_num
  rw [he,Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub,
    neg_mul_eq_mul_neg,neg_neg,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

theorem countableInformation_finite_of_binary_length {J : Type*}
    (p : J→ℝ≥0∞) (hp : ∀ j,p j≤1) (length : J→ℕ)
    (hK : (∑' j,referenceBinaryLength (length j))≠∞)
    (hMean : (∑' j,p j*↑(length j))≠∞) :
    (∑' j,countableInformation (p j))≠∞ := by
  have h (j : J) := countableInformation_le_reference (hp j)
    (referenceBinaryLength_le_one (length j)) (referenceBinaryLength_nonzero (length j))
  simp_rw [referenceBinaryLength_log,← mul_assoc] at h
  have hu := (_root_.tsum_le_tsum (α := ENNReal)) h
  rw [(_root_.tsum_add (α := ENNReal)),ENNReal.tsum_mul_right] at hu
  exact ne_of_lt (hu.trans_lt (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top hMean.lt_top ENNReal.ofReal_lt_top,hK.lt_top⟩))

#print axioms countableInformation_finite_of_binary_length
end Response.SATModel.ReverseReport

