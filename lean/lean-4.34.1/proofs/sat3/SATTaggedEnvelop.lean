module

public import SATTaggedChord
public import SATTaggedOuter
@[expose] public section

/-! A separable certificate: the same pointwise node test supplies every
conditional law because the affine correction integrates to zero. -/
noncomputable section
namespace Response.SATSign.Tagged
open Finset Set

def envelope (P K : ℝ → ℝ) (A B C : ℕ → ℝ) (N : ℕ) (x y : ℝ) : ℝ :=
  P (1-x) + ∑ i ∈ range N, (A i+B i*K (1-x)-C i*(1-x)^2) * nodeWeight (i+1) y

theorem inner_chord (P K : ℝ → ℝ) (A B C : ℕ → ℝ) (N : ℕ)
    {x y z L a b H l r : ℝ}
    (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hk : ∀ i ∈ range N, 0 ≤ A i+B i*K (1-x^2)-C i*(1-x^2)^2)
    (hu : (∑ i ∈ range N, (A i+B i*K (1-x^2)-C i*(1-x^2)^2)) ≤ H)
    (hl : l ≤ node (envelope P K A B C N) x y L)
    (hr : r ≤ node (envelope P K A B C N) x z L) :
    min l r-(2*max L 0+8*H)*(z-y)^2/8 ≤
      node (envelope P K A B C N) x (a*y+b*z) L := by
  let w i := A i+B i*K (1-x^2)-C i*(1-x^2)^2
  let E t := ∑ i ∈ range N, w i * nodeWeight (i+1) t
  have hc : 0 ≤ H := (sum_nonneg hk).trans hu
  have hh : a*b ≤ 1/4 := by nlinarith only [sq_nonneg (a-b),congrArg (·^2) hab]
  have hc' : a*E y+b*E z-E (a*y+b*z) ≤ a*b*(z-y)^2/2 * 8 * H := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
    unfold E
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h := mul_le_mul_of_nonneg_left (cell_chord (i+1) hy hz ha hb hab) (hk i hi)
    unfold w
    linarith only [h]
  have hL : a*b*L ≤ 1/4 * max L 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg ha hb)).trans
      (mul_le_mul_of_nonneg_right hh (le_max_right _ _))
  have he : a*y^2+b*z^2-(a*y+b*z)^2=a*b*(z-y)^2 := by
    linear_combination -(a*y^2+b*z^2)*hab
  have hN (t : ℝ) : node (envelope P K A B C N) x t L =
      P (1-x^2)+E t+x-t/x+L*(t^2-x^2) := rfl
  have hbase := add_le_add
    (mul_le_mul_of_nonneg_left ((min_le_left l r).trans hl) ha)
    (mul_le_mul_of_nonneg_left ((min_le_right l r).trans hr) hb)
  rw [← add_mul,hab,one_mul,hN,hN] at hbase
  rw [hN]
  have hm := mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg (z-y)) hc)
  have hmix := mul_le_mul_of_nonneg_right hL (sq_nonneg (z-y))
  have hf := congrArg (·*(P (1-x^2)+x-L*x^2)) hab
  simp only [div_eq_mul_inv] at hbase ⊢
  linarith only [hbase,hc',hm,hmix,hf,congrArg (L*·) he]

#print axioms inner_chord
end Response.SATSign.Tagged
