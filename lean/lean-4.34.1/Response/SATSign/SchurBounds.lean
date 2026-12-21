module

public import Response.SATSign.SchurData
public import Response.SATSign.SignedPolynomial
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Algebra.Order.Floor.Ring
@[expose] public section

namespace Response.SATSign.Schur
open Finset

theorem qfloor_real (q : ℚ) : qfloor q = ⌊(q : ℝ)⌋ := by
  rw [Rat.floor_cast,Rat.floor_def']
  rfl

theorem exp_rat_bounds (q : ℚ) (hq : -32 ≤ q) (hq' : q ≤ 31) :
    (exLo q : ℝ) ≤ Real.exp (q : ℝ) ∧ Real.exp (q : ℝ) ≤ (exHi q : ℝ) := by
  let u := qfloor (q*orbitScale)
  let d := orbitScale
  have hdInt : (0:ℤ) < d := by decide
  have hd : (0:ℝ) < (d:ℝ) := by exact_mod_cast hdInt
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hF : u = ⌊(q : ℝ)*(d : ℝ)⌋ := by
    unfold u d
    rw [qfloor_real, Rat.cast_mul,Rat.cast_intCast]
  have h0 : (-32:ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : (q : ℝ) ≤ 31 := by exact_mod_cast hq'
  have hl : -32*d ≤ u := by
    rw [hF,Int.le_floor]
    have hh : (↑((-32 : ℤ)*d) : ℝ) = -32*(d:ℝ) := by push_cast; rfl
    rw [hh]
    exact mul_le_mul_of_nonneg_right h0 hd.le
  have hu : (u : ℝ) ≤ (q : ℝ)*(d : ℝ) := by rw [hF]; exact Int.floor_le _
  have hu' : (q : ℝ)*(d : ℝ) < (u : ℝ)+1 := by rw [hF]; exact Int.lt_floor_add_one _
  have mh : (u : ℝ)+1 ≤ 32*(d : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right h1 hd.le
    linarith
  have h32 : u + 1 ≤ 32*d := by exact_mod_cast mh
  have ha := expEnclosure_sound u (abs_le.2 ⟨hl,by omega⟩)
  have hb := expEnclosure_sound (u+1) (abs_le.2 ⟨by omega,h32⟩)
  have hL : (u : ℝ)/(d : ℝ) ≤ (q : ℝ) := (div_le_iff₀ hd).2 hu
  have hU : (q : ℝ) ≤ ((u+1 : ℤ) : ℝ)/(d : ℝ) :=
    (le_div_iff₀ hd).2 (by exact_mod_cast hu'.le)
  have lhs : ((expEnclosure u).lo : ℝ)/(d : ℝ) ≤ Real.exp (q : ℝ) := by
    apply (div_le_iff₀ hd).2
    exact ha.1.trans (by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL) hd.le)
  have rhs : Real.exp (q : ℝ) ≤ ((expEnclosure (u+1)).hi : ℝ)/(d : ℝ) := by
    apply (le_div_iff₀ hd).2
    have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hU) hd.le
    simpa only [mul_comm] using hh.trans hb.2
  simpa only [exLo,exHi,Rat.cast_div,Rat.cast_intCast] using And.intro lhs rhs

/-- Pointwise semantic contract for each triple used by the integer/rational
Schur checker. The boxed lower and upper constants are actually exponential
bounds, and the second-order remainder is nonnegative. -/
theorem triple_sound (j : ℕ) {y : ℝ}
    (hx : -32 ≤ midExp j) (hr : 0 ≤ radExp j) (hu : midExp j + radExp j ≤ 31)
    (hy : |y - (midExp j : ℝ)| ≤ (radExp j : ℝ)) :
    ∃ e u : ℝ, |e| ≤ ((triple j).2.1 : ℝ) ∧
      (0 ≤ u ∧ u ≤ ((triple j).2.2 : ℝ)) ∧
      Real.exp y = ((triple j).1 : ℝ)*(1+y-(midExp j : ℝ))+e+u := by
  let t : ℝ := (midExp j : ℝ)
  let r : ℝ := (radExp j : ℝ)
  have ht' : midExp j ≤ 31 := by linarith
  have hx' : -32 ≤ midExp j + radExp j := by linarith
  obtain ⟨hl,hh⟩ := exp_rat_bounds (midExp j) hx ht'
  obtain ⟨_,htr⟩ := exp_rat_bounds (midExp j + radExp j) hx' hu
  rw [Rat.cast_add] at htr
  let l : ℝ := exLo (midExp j)
  let g : ℝ := exHi (midExp j)
  refine ⟨(Real.exp t-l)*(1+y-t), expResid t y,?_,⟨expResid_nonneg _ _,?_⟩,?_⟩
  · have hty : |1+y-t| ≤ 1+r := by
      rw [show (1+y-t) = 1+(y-t) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hy])
    have hpos : 0 ≤ Real.exp t-l := by dsimp [t,l] at *; linarith
    have hG : Real.exp t-l ≤ g-l := by dsimp [t,l,g] at *; linarith
    have hGl : 0 ≤ g-l := hpos.trans hG
    unfold triple
    push_cast
    rw [abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul hG hty (abs_nonneg _) hGl
  · calc
      _ ≤ Real.exp (t+r) * r^2/2 := expResid_le_sq hy
      _ ≤ ((triple j).2.2 : ℝ) := by
        unfold triple
        push_cast
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htr (sq_nonneg _)) (by norm_num)
  · unfold triple expResid
    dsimp only [l]
    ring

end Response.SATSign.Schur
