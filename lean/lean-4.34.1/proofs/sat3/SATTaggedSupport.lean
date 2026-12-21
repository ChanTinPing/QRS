module

public import SATTaggedRatio
@[expose] public section

/-! Use either the square bound, or a product of endpoint bounds
for the second gap. Both share the same first moment. -/
noncomputable section
namespace Response.SATSign.Tagged
open Real Set

theorem gap_support {a A t T x y E L U u s : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Icc a A) (hy : y ∈ Icc t T) (hy₀ : 0 ≤ y) (hyx : y ≤ x)
    (hU : ratio a (min T a) ≤ U) (hL : L ≤ ratio A t) (hE : E ≤ exp (t-A))
    (hu : 0 ≤ u) (hs : u*s ≤ 1-U)
    (hh : u ≤ 1-U ∨ u*(1-L) ≤ 1-U*(2-E)) :
    u*s ≤ firstGap x y ∧ u*firstGap x y ≤ secondGap x y := by
  obtain ⟨hl,hh'⟩ := ratio_bounds ha hx hy hyx
  have hlow := hL.trans hl
  have hupp := hh'.trans hU
  have hn : 0 ≤ ratio x y :=
    div_nonneg (mul_nonneg (exp_nonneg _) (highBluePsi_nonneg _)) (highBluePsi_nonneg _)
  have hg := sub_le_sub_left hupp 1
  refine ⟨hs.trans hg,?_⟩
  rcases hh with h | h
  · have hk : u ≤ firstGap x y := h.trans hg
    refine le_trans ?_ (ratio_square (ha.trans hx.1) hy₀)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hk (hu.trans hk)
  · have hh₀ := hE.trans (exp_le_exp.mpr (sub_le_sub hy.1 hx.2))
    have h₁ : 0 ≤ 2-exp (y-x) :=
      sub_nonneg.mpr ((exp_le_one_iff.mpr (sub_nonpos.mpr hyx)).trans (by norm_num))
    have h₂ := mul_le_mul hupp (sub_le_sub_left hh₀ 2) h₁ (hn.trans hupp)
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hlow 1) hu).trans
      (h.trans (sub_le_sub_left h₂ 1))

theorem ratio_lower {a t x v y L : ℝ} (ha : a ≤ 1)
    (hx : x ≤ exp (-a)) (hv : v ≤ highBluePsi (a-t)) (hy : highBluePsi a ≤ y)
    (hv₀ : 0 ≤ v) (hL : 0 ≤ L) (h : L*y ≤ x*v) : L ≤ ratio a t :=
  (le_div_iff₀ (psi_pos ha)).mpr ((mul_le_mul_of_nonneg_left hy hL).trans
    (h.trans (mul_le_mul hx hv hv₀ (exp_nonneg _))))

theorem ratio_upper {a t x v y U : ℝ} (ha : a ≤ 1)
    (hx : exp (-a) ≤ x) (hv : highBluePsi (a-t) ≤ v) (hy : y ≤ highBluePsi a)
    (hU : 0 ≤ U) (h : x*v ≤ U*y) : ratio a t ≤ U :=
  (div_le_iff₀ (psi_pos ha)).mpr ((mul_le_mul hx hv (highBluePsi_nonneg _) ((exp_nonneg _).trans hx)).trans
    (h.trans (mul_le_mul_of_nonneg_left hy hU)))

#print axioms gap_support
end Response.SATSign.Tagged