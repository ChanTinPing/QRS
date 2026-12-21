module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section

open Complex
noncomputable section
namespace Response.SAT.Disk

theorem near {q w : ℝ} (hq : 0 ≤ q) (hu : q ≤ 2) (ht : w ≤ 1)
    {v : ℝ} (hv : 1 - w + q^2*w^2 ≤ v) (hl : (1-q*w)^2 ≤ v) :
    3*q/8 ≤ v := by
  rcases le_total q (1/2) with h|h
  · have h1 := mul_le_of_le_one_right hq ht
    nlinarith [sq_nonneg (1-q*w-1/2)]
  rcases le_total (q^2) (1/2) with j|j
  · have he : 0 ≤ (1-w) * (1-q^2*(1+w)) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith [sq_nonneg (q-1/2)]
  rcases le_total q 1 with h'|h'
  · have he := mul_le_mul_of_nonneg_right j (sq_nonneg w)
    nlinarith [sq_nonneg (1-w)]
  have he := mul_le_mul_of_nonneg_right (show 1 ≤ q^2 by nlinarith) (sq_nonneg w)
  nlinarith [sq_nonneg (w-1/2)]

theorem far {q w : ℝ} (hq : 2 ≤ q) (hw : 0 ≤ w) :
    3*(1+q*w)^2/8 ≤ 1-w+q^2*w^2 := by
  nlinarith [sq_nonneg (1-q*w)]

theorem pos_factor {r t L : ℝ} (hu : L ≤ 2) :
    (2+L)/4 * (r+t*L)^2 ≤ r^2+r*t*L^2+(t*L)^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (r-t*L))]

theorem errors {d e f : ℝ} (hd : d ≤ 6.40018) (he0 : 0 ≤ e)
    (he : e ≤ 9.9 * 10^(-7:ℤ)) (hf : f ≤ 8.3 * 10^(-8:ℤ)) :
    (8+(4+64/9))*(d*e+f) < 0.000123 := by
  have h := mul_le_mul hd he he0 (by norm_num)
  norm_num at h hf
  linarith

variable {p z k : ℂ} {a b r t w : ℝ}

theorem affine_sq (z : ℂ) (r t : ℝ) :
    ‖(r:ℂ)+t*z‖^2 = r^2 + 2*r*t*z.re + t^2*‖z‖^2 := by
  simp only [Complex.sq_norm,normSq_apply,add_re,mul_re,ofReal_re,ofReal_im,
    add_im,mul_im]
  ring

theorem retention (hp : ‖p‖ < 1) :
    0 < ‖1-p‖ ∧ ‖1-p‖ ≤ 2 ∧ ‖1-p‖^2 ≤ 2*(1-p).re := by
  refine ⟨?_,(norm_sub_le 1 p).trans (by rw [norm_one]; linarith),?_⟩
  · rw [norm_pos_iff,sub_ne_zero]
    intro h
    rw [← h,norm_one] at hp
    exact lt_irrefl _ hp
  have hv : ‖p‖^2 < 1 := by nlinarith [norm_nonneg p]
  simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,one_re,one_im] at hv ⊢
  linarith

theorem negative_ratio (ha : 0 ≤ a) (hu : a ≤ 1) (hb : 0 < b) (hv : b ≤ 1)
    (hp : ‖p‖ < 1) :
    -(1:ℝ)/2 ≤ ((a:ℂ) * (((b:ℂ)*(1-p))⁻¹ - 1)).re := by
  obtain ⟨hl,_,he⟩ := retention hp
  have hf : (1:ℝ)/2 ≤ (((b:ℂ)*(1-p))⁻¹).re := by
    rw [inv_re,normSq_eq_norm_sq,norm_mul,norm_real,Real.norm_of_nonneg hb.le,mul_re,
      ofReal_re,ofReal_im,zero_mul,sub_zero]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left he hb.le,
      mul_le_mul_of_nonneg_right (show b*b ≤ b by nlinarith) (sq_nonneg ‖1-p‖)]
  rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,sub_re,one_re]
  nlinarith

theorem minus_estimate (hk : -(1:ℝ)/2 ≤ k.re) (hw : 0 ≤ w) (ht : w ≤ 1) :
    (‖k‖ ≤ 2 → 3*‖k‖/8 ≤ ‖1+k*w‖^2) ∧
    (2 ≤ ‖k‖ → 3*(1+‖k‖*w)^2/8 ≤ ‖1+k*w‖^2) := by
  have he : ‖1+k*w‖^2 = 1 + 2*k.re*w + ‖k‖^2*w^2 := by
    simpa only [Complex.ofReal_one,one_pow,mul_comm (w:ℂ) k] using
      (affine_sq k 1 w).trans (by ring : _ = 1+2*k.re*w+‖k‖^2*w^2)
  have hg : 1-w+‖k‖^2*w^2 ≤ ‖1+k*w‖^2 := by nlinarith
  refine ⟨fun h => near (norm_nonneg _) h ht hg ?_,fun h => (far h hw).trans hg⟩
  have hc := (abs_le.mp (abs_re_le_norm k)).1
  nlinarith

theorem plus_estimate (hp : ‖p‖ < 1) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ‖1-p‖ * (r+t*min ‖1-p‖ 1)^2 ≤
    2*min ‖1-p‖ 1 * ‖(r:ℂ)+t*(1-p)‖^2 := by
  obtain ⟨hl,hu,he⟩ := retention hp
  have hn := pos_factor (r := r) (t := t) hu
  have hm : (2+‖1-p‖)/4 * (r+t*‖1-p‖)^2 ≤ ‖(r:ℂ)+t*(1-p)‖^2 := by
    rw [affine_sq]
    apply hn.trans
    nlinarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hr ht)]
  rcases le_total ‖1-p‖ 1 with h|h
  · rw [min_eq_left h]
    have hq := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ (2+‖1-p‖)/4 by linarith)
      (sq_nonneg (r+t*‖1-p‖))
    nlinarith only [mul_le_mul_of_nonneg_left (hq.trans hm) hl.le]
  rw [min_eq_right h]
  have hh : (r+t*1)^2 ≤ (r+t*‖1-p‖)^2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  nlinarith only [hm,mul_le_mul_of_nonneg_left hh hl.le,
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (r+t*‖1-p‖))]

end Response.SAT.Disk
