module

public import SATTaggedSlope
public import SATTaggedFlow
@[expose] public section

/-! A signed derivative cap gives the root tangent over the entire
unmeshed interval. No limiting argument at x=0 is required. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Set Finset

theorem tangents (L : List Nat) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    (1-z)*evalAt z (slope L) ≤ (L.sum:ℝ)-evalAt z L ∧
    (L.sum:ℝ)-evalAt z L ≤ (1-z)*(slope L).sum := by
  rw [← eval_at_one,← eval_at_one,slope_eval,slope_eval,terms 1,terms z]
  simp only [one_pow,mul_one,mul_sum,← sum_sub_distrib]
  constructor
  · refine sum_le_sum fun i _ => ?_
    have h := three_cells i hz
    have h₂ := mul_nonneg (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_nonneg (α:=ℝ) (i-1)))
      (sq_nonneg (1-z))) (pow_nonneg hz.1 (i-2))
    have h₁ : (1-z)*(i:ℝ)*z^(i-1) ≤ 1-z^i := by linarith only [h,h₂]
    linarith only [mul_le_mul_of_nonneg_left h₁ (by unfold coeff; positivity : 0 ≤ coeff L i)]
  · refine sum_le_sum fun i _ => ?_
    have h := one_add_mul_le_pow (by linarith only [hz.1] : -2 ≤ z-1) i
    rw [show 1+(z-1)=z by ring] at h
    linarith only [mul_le_mul_of_nonneg_left h (by unfold coeff; positivity : 0 ≤ coeff L i)]

def origin (S N i : Nat) (U V : List Nat) : Bool :=
  decide (V.sum+S ≤ U.sum) &&
  decide (i*(slope U).sum ≤ N*S + i*run false (N*N) (N*N-i*i) (slope V))

theorem origin_sound {S N i : Nat} {U V : List Nat}
    (hS : 0 < S) (hN : 0 < N) (hi : i ≤ N) (ht : origin S N i U V = true)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hi' : x ≤ (i:ℝ)/N) :
    1-x ≤ signed S U V (1-x^2) := by
  let z := 1-x^2
  have hz : z ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.2 (pow_le_one₀ hx.1 hx.2),sub_le_self _ (sq_nonneg x)⟩
  have hz' : 0 ≤ 1-((i:ℝ)/N)^2 :=
    sub_nonneg.2 (pow_le_one₀ (by positivity) ((div_le_one (by positivity : 0 < (N:ℝ))).2
      (Nat.cast_le.mpr hi)))
  have h := run_lo (Nat.mul_pos hN hN) (N*N-i*i) (slope V)
  rw [(grid_sq hN hi).2] at h
  have hl := h.trans (eval_mono hz' (sub_le_sub_left (pow_le_pow_left₀ hx.1 hi' 2) 1) _).2
  simp only [origin,Bool.and_eq_true,decide_eq_true_eq] at ht
  have H₁ := Nat.cast_le (α:=ℝ) |>.mpr ht.1
  have H₂ := Nat.cast_le (α:=ℝ) |>.mpr ht.2
  simp only [Nat.cast_mul,Nat.cast_add] at H₁ H₂
  have H₃ : x*(((slope U).sum:ℝ)-evalAt z (slope V)) ≤ (S:ℝ) := by
    rcases le_total ((slope U).sum:ℝ) (evalAt z (slope V)) with h'|h'
    · exact (mul_nonpos_of_nonneg_of_nonpos hx.1 (sub_nonpos.mpr h')).trans (by positivity)
    refine (mul_le_mul_of_nonneg_right hi' (sub_nonneg.mpr h')).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [H₂,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) i)]
  change 1-x ≤ signed S U V z
  rw [signed,le_div_iff₀ (by positivity)]
  have hu := (tangents U hz).2
  have hv := (tangents V hz).1
  rw [show 1-z=x^2 by unfold z;ring] at hu hv
  linarith only [H₁,hu,hv,mul_le_mul_of_nonneg_left H₃ hx.1]

#print axioms origin_sound
end Response.SATSign.Tagged.Packing
