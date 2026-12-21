module

public import Response.SAT.GDest
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open Green (Coeff)

def factor (w : Domain → ℝ) (i j : Domain) (Y : UnitInterval) :=
  2 / denom i j ^ 3 * (Y.val / (1-(v i*v j)*Y.val)) / (w i*w j)

theorem avg_factor (ρ : Law) (w : Domain → ℝ) (i j : Domain) :
    (∫ Y, factor w i j Y ∂ρ.toMeasure) = K ρ w i j := by
  unfold factor K core axis
  rw [integral_div,integral_const_mul]

def step (k l : Coeff) (j : Domain) (Z : UnitInterval) : ℝ :=
  Z.val*det k^2 / (right k (u j)^3 * right l (1-v j*Z.val))

def raw (k l : Coeff) (i j : Domain) (Y Z : UnitInterval) :=
  Green.bend k.a k.b k.c k.d (u i) (u j) * (Y.val*Z.val) /
    l.eval (1-v i*Y.val) (1-v j*Z.val)

variable {k l : Coeff} {i j : Domain} {Z : UnitInterval} {w : Domain → ℝ}

theorem vanish (h : det k = 0) (l : Coeff) (i j : Domain) (Y Z : UnitInterval) :
    raw k l i j Y Z = 0 := by
  unfold det at h
  simp [raw,Green.bend,h]

theorem step_nn (hk : Good k (u j)) (hl : Good l (1-v j*Z.val)) :
    0 ≤ step k l j Z :=
  div_nonneg (mul_nonneg Z.property.1 (sq_nonneg _))
    (mul_pos (pow_pos hk.pos 3) hl.pos).le

theorem raw_eq (g : Gauge w) (hk : Good k (u j)) (hl : Good l (1-v j*Z.val))
    (Y : UnitInterval) :
    raw k l i j Y Z / (w i*w j) =
      (step k l j Z * w (dest hk hl) / w j) * factor w i (dest hk hl) Y := by
  have he : raw k l i j Y Z =
      2*det k^2/(k.eval (u i) (u j))^3*(Y.val*Z.val) /
        l.eval (1-v i*Y.val) (1-v j*Z.val) := rfl
  rw [he,subst_post hk hl,subst_prior hk hl]
  unfold step factor
  have hw := (g.pos (dest hk hl)).ne'
  simp only [div_eq_mul_inv,mul_inv,mul_pow]
  have hi : (w i)⁻¹ = (w i)⁻¹ * (w (dest hk hl) * (w (dest hk hl))⁻¹) := by
    rw [mul_inv_cancel₀ hw,mul_one]
  conv_lhs => rw [hi]
  ring

theorem raw_int (ρ : Law) (g : Gauge w) (hk : Good k (u j))
    (hl : Good l (1-v j*Z.val)) :
    (∫ Y, raw k l i j Y Z / (w i*w j) ∂ρ.toMeasure) =
      (step k l j Z * w (dest hk hl) / w j) * K ρ w i (dest hk hl) := by
  simp only [raw_eq g hk hl,integral_const_mul,avg_factor]
end Response.SAT.Frame
#print axioms Response.SAT.Frame.raw_int
