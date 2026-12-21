module

public import Response.Regular.ResidualCounts
public import Response.Regular.ResidualScale
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular.Residual

variable {k n : ℕ} {p η : ℝ} {g : FixedInput (Fin k) n p}

theorem floor_pos (g : FixedInput (Fin k) n p) (η : ℝ) : 0 < B k n p η := by
  have t := g.letter none
  have q0 := g.qpos
  rw [plantedLetter,Fintype.card_fin] at t
  rw [Fintype.card_fin] at q0
  unfold B
  positivity

theorem scalar (g : FixedInput (Fin k) n p) (hη : η ≤ 1) (h : scale k n p ≤ 0.001)
    {N M : ℝ} (pos : 0 < N) (lo : N * B k n p η ≤ M) :
    2 * k * (N * A k n p η)^2 / M ≤ 0.001 * N/k := by
  have kk := g.many
  have q0 := g.qpos
  have z0 := g.star_pos
  rw [Fintype.card_fin] at kk q0 z0
  have hk : 0 < (k:ℝ) := by positivity
  have base : 0 < N*B k n p η := mul_pos pos (floor_pos g η)
  refine (div_le_div_of_nonneg_left (by positivity) base lo).trans ?_
  have eq : 2 * k * (N*A k n p η)^2 / (N*B k n p η) =
      (N/k) * (scale k n p * (exp (3*η)/exp 3)) := by
    have t := g.letter none
    rw [plantedLetter,Fintype.card_fin] at t
    rw [show (3:ℝ)*η = η+η+η by ring,exp_add,exp_add,scale,A,B,exp_neg]
    field_simp
  have r : exp (3*η)/exp 3 ≤ 1 := (div_le_one (exp_pos _)).mpr (exp_le_exp.mpr (by linarith))
  rw [eq,show (0.001:ℝ)*N/k = N/k*0.001 by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have nn : 0 ≤ scale k n p := by unfold scale; positivity
  exact (mul_le_of_le_one_right nn r).trans h

end Response.Regular.Residual
