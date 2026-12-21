module

public import SATMidExists
@[expose] public section

/-! Bounded real multipliers depending only on total degree. -/

noncomputable section
namespace Response.SATSign.Middle
open SAT
open scoped RealInnerProductSpace

structure Mult where
  weight : ℕ → ℝ
  bound : ℝ
  nn : 0 ≤ bound
  le : ∀ n, |weight n| ≤ bound

def degree (i : Index) := i.1+i.2

namespace Mult

private theorem pointwise (m : Mult) (z : Space) (i : Index) :
    ‖m.weight (degree i) * z i‖ ≤ ‖(m.bound • z : Space) i‖ := by
  rw [FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,norm_mul,norm_mul,Real.norm_eq_abs,
    Real.norm_of_nonneg m.nn]
  exact mul_le_mul_of_nonneg_right (m.le _) (norm_nonneg _)

private def lin (m : Mult) : Space →ₗ[ℝ] Space where
  toFun z := ⟨fun i => m.weight (degree i) * z i,
    (lp.memℓp (m.bound • z : Space)).mono' (m.pointwise z)⟩
  map_add' z w := by
    apply lp.ext
    funext i
    exact mul_add (m.weight (degree i)) (z i) (w i)
  map_smul' c z := by
    apply lp.ext
    funext i
    exact mul_left_comm (m.weight (degree i)) c (z i)

def act (m : Mult) : Space →L[ℝ] Space :=
  m.lin.mkContinuous m.bound fun z =>
    (lp.norm_mono (by norm_num : (2:ENNReal) ≠ 0)
      (x := m.lin z) (y := m.bound • z) (m.pointwise z)).trans_eq
      (by rw [norm_smul,Real.norm_of_nonneg m.nn])

theorem coord (m : Mult) (z : Space) (i : Index) :
    m.act z i = m.weight (degree i) * z i := rfl

theorem symm (m : Mult) (z w : Space) : ⟪m.act z,w⟫ = ⟪z,m.act w⟫ := by
  apply (has_inner (m.act z) w).unique
  refine (has_inner z (m.act w)).congr_fun fun i => ?_
  rw [coord,coord]
  ring

theorem commute (m n : Mult) (z : Space) : m.act (n.act z) = n.act (m.act z) := by
  apply lp.ext
  funext i
  rw [coord,coord,coord,coord,mul_left_comm]

end Mult

abbrev Factor := Set.Icc (0:ℝ) 1

def dilate (b : Factor) : Mult where
  weight k := b.val^k
  bound := 1
  nn := zero_le_one
  le k := by
    rw [abs_of_nonneg (pow_nonneg b.property.1 _)]
    exact pow_le_one₀ b.property.1 b.property.2

def shrink (b : Factor) (p : Param) : Param :=
  ⟨b.val*p.val,mul_nonneg b.property.1 p.property.1,
    (mul_le_of_le_one_left p.property.1 b.property.2).trans_lt p.property.2⟩

def damp (b : Factor) (r : Place) : Place := (shrink b r.1,shrink b r.2)

theorem dilate_atom (b : Factor) (r : Place) :
    (dilate b).act (atom r) = atom (damp b r) := by
  apply lp.ext
  funext i
  rw [Mult.coord,atom_coord,atom_coord]
  simp only [dilate,degree,generator,damp,shrink,pow_add,mul_pow]
  ring

end Response.SATSign.Middle
