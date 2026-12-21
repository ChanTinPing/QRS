module

public import Response.SATSign.GammaWeights
@[expose] public section

namespace Response.SATSign
open Complex

noncomputable def betaCoeff (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | h+1 => (h-z)/(h+1 : ℕ) * betaCoeff z h

theorem betaCoeff_first (z : ℂ) : betaCoeff z 1 = -z := by
  simp [betaCoeff]

theorem betaCoeff_ratio_sq (n h : ℕ) (t : ℝ) :
    ‖((h:ℂ)-spectralZ n t)/(h+1 : ℕ)‖^2 =
      (((h:ℝ)-(n:ℝ)/2)^2+t^2)/(((h+1 : ℕ) : ℝ)^2) := by
  have hr : ‖(h:ℂ)-spectralZ n t‖^2 = ((h:ℝ)-(n:ℝ)/2)^2+t^2 := by
    rw [pow_two,Complex.norm_mul_self_eq_normSq]
    unfold spectralZ Complex.normSq
    simp
    ring
  rw [norm_div,div_pow,hr,Complex.norm_natCast]
  
theorem betaCoeff_ratio_lattice (n h j : ℕ) :
    ‖((h:ℂ)-spectralZ n ((j:ℝ)/8))/(h+1 : ℕ)‖^2 ≤ 1 ↔
      j^2+16*n^2 ≤ 64*((n+2)*h+1) := by
  rw [betaCoeff_ratio_sq]
  have hd : (0:ℝ) < ((h+1 : ℕ) : ℝ)^2 := by positivity
  rw [div_le_one hd]
  constructor
  · intro hs
    exact_mod_cast (show (j:ℝ)^2+16*(n:ℝ)^2 ≤ 64*(((n:ℝ)+2)*h+1) by
      push_cast at hs
      nlinarith)
  · intro hh
    have h' : (j:ℝ)^2+16*(n:ℝ)^2 ≤ 64*(((n:ℝ)+2)*h+1) := by exact_mod_cast hh
    push_cast
    nlinarith

theorem betaCoeff_normSq_succ (n h : ℕ) (t : ℝ) :
    ‖betaCoeff (spectralZ n t) (h+1)‖^2 =
       (((h:ℝ)-(n:ℝ)/2)^2+t^2)/(((h+1 : ℕ):ℝ)^2) * ‖betaCoeff (spectralZ n t) h‖^2 := by
  rw [betaCoeff,Complex.norm_mul,mul_pow,betaCoeff_ratio_sq]

theorem betaCoeff_tail_nonincreasing (n h j : ℕ)
    (hcut : j^2+16*n^2 ≤ 64*((n+2)*h+1)) :
    ∀ k ≥ h, ‖betaCoeff (spectralZ n ((j:ℝ)/8)) k‖^2 ≤
      ‖betaCoeff (spectralZ n ((j:ℝ)/8)) h‖^2 := by
  have hstep (k : ℕ) (hk : h≤k)
      (ih : ‖betaCoeff (spectralZ n ((j:ℝ)/8)) k‖^2 ≤
         ‖betaCoeff (spectralZ n ((j:ℝ)/8)) h‖^2) :
      ‖betaCoeff (spectralZ n ((j:ℝ)/8)) (k+1)‖^2 ≤
         ‖betaCoeff (spectralZ n ((j:ℝ)/8)) h‖^2 := by
    have hcut' := hcut.trans
      (show 64*((n+2)*h+1) ≤ 64*((n+2)*k+1) by gcongr)
    rw [betaCoeff,Complex.norm_mul,mul_pow]
    have ho := (betaCoeff_ratio_lattice n k j).2 hcut'
    exact (mul_le_of_le_one_left (sq_nonneg _) ho).trans ih
  exact Nat.le_induction le_rfl hstep

end Response.SATSign
