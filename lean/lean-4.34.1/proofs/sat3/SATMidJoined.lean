module

public import SATMidPanels
public import SATMidNodes
public import Mathlib.Analysis.Convex.Deriv
@[expose] public section

/-! Concavity of the common-warning response turns five scalar tests into
a price valid on the whole regular-survival interval. -/

noncomputable section
namespace Response.SATSign.MidCut
open Finset Set
set_option maxHeartbeats 1800000

private theorem row_concave :
    ConcaveOn ℝ (Ici 0) (fun x : ℝ => x * row (1-x^2)) := by
  let f (x : ℝ) := 1.265*x-0.679*x^3+0.334*x^5-0.072*x^7
  let g (x : ℝ) := 1.265-2.037*x^2+1.67*x^4-0.504*x^6
  let h (x : ℝ) := -4.074*x+6.68*x^3-3.024*x^5
  have he : (fun x : ℝ => x * row (1-x^2)) = f := by funext x; unfold f row; ring
  rw [he]
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=g) (f'':=h) (convex_Ici _)
    (by unfold f; fun_prop)
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    convert (((((hasDerivAt_id' x).const_mul 1.265).sub
      ((hasDerivAt_pow 3 x).const_mul 0.679)).add
      ((hasDerivAt_pow 5 x).const_mul 0.334)).sub
      ((hasDerivAt_pow 7 x).const_mul 0.072)) using 1
    unfold g
    norm_num
    ring
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    convert (((((hasDerivAt_pow 2 x).const_mul 2.037).const_sub 1.265).add
      ((hasDerivAt_pow 4 x).const_mul 1.67)).sub
      ((hasDerivAt_pow 6 x).const_mul 0.504)) using 1
    unfold h
    norm_num
    ring
  intro x hx
  have hx' : 0 ≤ x := interior_subset hx
  unfold h
  linarith only [hx',mul_nonneg hx' (sq_nonneg (3.024*x^2-3.34))]

theorem tax_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ tax z :=
  add_nonneg (by positivity) (sum_nonneg fun j _=> by unfold tip; positivity)

private theorem join {l h u v x y : ℝ} (hl : 0 ≤ l) (he : l < h)
    (hx : l ≤ x) (hx' : x ≤ h) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h₁ : 0 ≤ (1+y)*(u+core l y)-y) (h₂ : 0 ≤ (1+y)*(v+core h y)-y)
    (h₃ : 0 ≤ x*fee (1-x^2)-((x-l)*v+(h-x)*u)/(h-l)) :
    0 ≤ (1+y)*(x*fee (1-x^2)+core x y)-y := by
  let a := (h-x)/(h-l)
  let b := (x-l)/(h-l)
  have hd := sub_pos.mpr he
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx') hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx) hd.le
  have hs : a+b=1 := by unfold a b; field_simp; ring
  have hm : a*l+b*h=x := by unfold a b; field_simp; ring
  have H := row_concave.2 (show l ∈ Ici (0:ℝ) from hl)
    (show h ∈ Ici (0:ℝ) from hl.trans he.le) ha hb hs
  simp only [smul_eq_mul,hm] at H
  have ht := tax_nonneg (z:=1-y^2) (by nlinarith)
  have hc : a*core l y+b*core h y ≤ core x y := by
    unfold core
    linarith only [mul_le_mul_of_nonneg_left H (show 0 ≤ 1.8*y^2*(1+tax (1-y^2)) by positivity),
      congrArg (fun z => z*y^2) hm]
  have hr : a*u+b*v ≤ x*fee (1-x^2) := by
    rw [show a*u+b*v=((x-l)*v+(h-x)*u)/(h-l) by unfold a b; ring]
    exact sub_nonneg.mp h₃
  linarith only [mul_nonneg ha h₁,mul_nonneg hb h₂,
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 1+y by positivity),
    mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+y by positivity),congrArg (· * y) hs]

theorem regular_bound {x y : ℝ} (hx : 0.28 ≤ x) (hu : x ≤ 1)
    (hy : 0 ≤ y) (hv : y ≤ 1) : 0 ≤ (1+y)*(x*fee (1-x^2)+core x y)-y := by
  rcases le_total x 0.48 with h0|h0
  · apply join (l:=0.28) (h:=0.48) (by norm_num) (by norm_num) hx h0 hy hv
      (knot0 hy hv) (knot1 hy hv)
    have hp := line0 (x:=x-0.28) (by linarith) (by linarith)
    rw [sub_add_cancel] at hp
    linarith only [hp]
  rcases le_total x 0.7 with h1|h1
  · apply join (l:=0.48) (h:=0.7) (by norm_num) (by norm_num) h0 h1 hy hv
      (knot1 hy hv) (knot2 hy hv)
    have hp := line1 (x:=x-0.48) (by linarith) (by linarith)
    rw [sub_add_cancel] at hp
    linarith only [hp]
  rcases le_total x 0.85 with h2|h2
  · apply join (l:=0.7) (h:=0.85) (by norm_num) (by norm_num) h1 h2 hy hv
      (knot2 hy hv) (knot3 hy hv)
    have hp := line2 (x:=x-0.7) (by linarith) (by linarith)
    rw [sub_add_cancel] at hp
    linarith only [hp]
  apply join (l:=0.85) (h:=1) (by norm_num) (by norm_num) h2 (by linarith) hy hv
    (knot3 hy hv) (knot4 hy hv)
  have hp := line3 (x:=x-0.85) (by linarith) (by linarith)
  rw [sub_add_cancel] at hp
  linarith only [hp]

end Response.SATSign.MidCut
