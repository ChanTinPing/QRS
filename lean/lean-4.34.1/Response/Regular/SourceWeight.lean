module

public import Response.Regular.StarMark
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}

def sourceScale (p : ℝ) (d : ℕ) (a : Option C) :=
  rowScale p a ^ d / Z p (Fintype.card C) d

theorem source_weight (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (a : Option C) (x : Fin d → Option C) :
    (if signal x = a then starLaw p x else 0) =
      sourceScale p d a * (starRule (Fin d) a).event x *
      ∏ i, kernel (q p (Fintype.card C)) p a (x i) * portMass p (x i) := by
  have rs : rowScale p a ≠ 0 := by cases a <;> simp [rowScale,hp]
  have e (b) : kernel (q p (Fintype.card C)) p a b * portMass p b =
      (if allowed a b then 1 else 0) * plantedLetter C p b * (rowScale p a)⁻¹ := by
    rw [kernel_weight hp hq,div_eq_mul_inv]
    split <;> simp
  simp_rw [e]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,inv_pow]
  let w := wordMass (plantedLetter C p) x
  let u := Z p (Fintype.card C) d
  let r := rowScale p a ^ d
  have m (y v : ℝ) : r/u*y*(v*w*r⁻¹) = y*v*(w/u) := by
    have hr : r ≠ 0 := pow_ne_zero _ rs
    field_simp
  change _ = r/u * _ * (_ * w * r⁻¹)
  rw [m,star_event]
  simp only [gives_valid]
  unfold starLaw w u
  split_ifs <;> first | ring1 | tauto

end Response.Regular
