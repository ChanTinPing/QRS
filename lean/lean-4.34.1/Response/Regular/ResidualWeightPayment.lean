module

public import Response.Regular.ResidualWeightScale
public import Response.Regular.ResidualWeighted
public import Response.Regular.ResidualScalar
@[expose] public section

open Real
noncomputable section
namespace Response.Regular.Residual

variable {k n : ℕ} {p η : ℝ}

def weightCost (k n : ℕ) (p η : ℝ) :=
  ((n:ℝ)+1) * (exp η * (2*k*loadCost k n p / Z p k (n+1)))

theorem weight_payment (g : FixedInput (Fin k) n p) (hη : η ≤ 1) (u : 0 < 1-2*p)
    (h : weightScale k n p ≤ 1) : weightCost k n p η ≤ B k n p η / 4 := by
  have kk := g.many
  have q0 := g.qpos
  have z0 := g.star_pos
  have a : 0 < 1-k*p := by simpa only [plantedLetter,Fintype.card_fin] using g.letter none
  rw [Fintype.card_fin] at kk q0 z0
  have hk : 0 < (k:ℝ) := by positivity
  have nn : 0 ≤ weightScale k n p := by unfold weightScale; positivity
  have b := floor_pos g η
  have eq : weightCost k n p η =
      B k n p η / 4 * (weightScale k n p * (exp (2*η)/exp 2)) := by
    rw [two_mul,exp_add,weightScale,weightCost,B,loadCost,exp_neg]
    field_simp
    ring
  have r : exp (2*η)/exp 2 ≤ 1 := (div_le_one (exp_pos _)).mpr (exp_le_exp.mpr (by linarith))
  rw [eq]
  exact mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_right nn r).trans h)

end Response.Regular.Residual
