module

public import Response.SAT.GLens
@[expose] public section
open Real
noncomputable section
namespace Response.SAT.Frame
variable {p q x t : ℝ}

def bump (p q : ℝ) :=
  1 + lens 0.27 (p+q) - lens 0.27 p - lens 0.27 q
def β := 0.2606524 * (1-0.27:ℝ)^2 / (0.27^2*(2-0.27))

theorem lens_first (hx : x ∈ Set.Ico (0:ℝ) 1) (ht : t ∈ Set.Ico (0:ℝ) 1) :
    1+t*x ≤ lens t x := by
  have hh := sub_pos.mpr ((mul_le_of_le_one_left hx.1 ht.2.le).trans_lt hx.2)
  rw [lens,le_div_iff₀ hh]
  nlinarith only [sq_nonneg (t*x)]

theorem five_first (hx : x ∈ Set.Ico (0:ℝ) 1) : 1+0.2606524*x ≤ five x := by
  apply le_trans _ (blend_order (fun t ht => lens_first hx ht))
  exact le_of_eq (by unfold blend; ring)

theorem bump_eq (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1) :
    bump p q = 0.27^2 * p*q * (2-0.27*(p+q)) /
      ((1-0.27*p)*(1-0.27*q)*(1-0.27*(p+q))) := by
  have h₁ : 0 < 1-0.27*p := by linarith
  have h₂ : 0 < 1-0.27*q := by linarith
  have h₃ : 0 < 1-0.27*(p+q) := by linarith
  unfold bump lens
  field_simp
  ring

theorem bump_le (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1) :
    β * bump p q ≤ 0.2606524*p*q := by
  let z := 1-0.27*(p+q)
  have hz : 0.73 ≤ z := by unfold z; linarith
  have hu : z ≤ (1-0.27*p)*(1-0.27*q) := by
    unfold z; nlinarith only [mul_nonneg hp hq]
  have hx : 0 < z := by linarith
  have hv := hx.trans_le hu
  have hh : (1-0.27)^2*(2-0.27*(p+q)) ≤ (2-0.27)*((1-0.27*p)*(1-0.27*q)*z) := by
    rw [show 2-0.27*(p+q) = 1+z by unfold z; ring]
    nlinarith only [hz,mul_le_mul_of_nonneg_right hu hx.le,sq_nonneg (z-0.73)]
  rw [bump_eq hp hq hs,← mul_div_assoc,div_le_iff₀ (mul_pos hv hx)]
  unfold β
  unfold z at hh ⊢
  have he := mul_le_mul_of_nonneg_left hh (mul_nonneg hp hq)
  ring_nf at he ⊢
  linarith only [he]

theorem max_le_bump (hp : p ∈ Set.Ico (0:ℝ) 1) (hq : q ∈ Set.Ico (0:ℝ) 1)
    (hs : p+q ≤ 1) :
    max (five p-five q) 0 ≤ five p - 1 - β*bump p q := by
  have hb := bump_le hp.1 hq.1 hs
  apply max_le
  · linarith only [hb,five_first hq,mul_le_of_le_one_left hq.1 hp.2.le]
  linarith only [hb,five_first hp,mul_le_of_le_one_right hp.1 hq.2.le]

end Response.SAT.Frame