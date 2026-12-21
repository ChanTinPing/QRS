module

public import Response.Regular.RepairScales
public import Response.Regular.RepairPenalty
@[expose] public section

open Real
noncomputable section
namespace Response.Regular.Residual

set_option maxHeartbeats 600000 in
theorem penalty_scalar {p η N M : ℝ} {k n : ℕ} (g : FixedInput (Fin k) n p)
    (hη : η ≤ 1) (u : 0 < 1-2*p) (r : listScale k n p * weightScale k n p ≤ 1/100)
    (lo : N*B k n p η ≤ M) (many : 2 ≤ M) (pos : 0 ≤ N) :
    (k:ℝ)*(N*A k n p η)*(N*weightCost k n p η)/(M-1) ≤ M/100 := by
  have kk := g.many
  have q0 := g.qpos
  have z0 := g.star_pos
  have a : 0 < 1-k*p := by simpa only [plantedLetter,Fintype.card_fin] using g.letter none
  rw [Fintype.card_fin] at kk q0 z0
  have hk : 0 < (k:ℝ) := by positivity
  have nn : 0 ≤ weightScale k n p := by unfold weightScale; positivity
  have b := floor_pos g η
  let m := N*B k n p η
  have e : exp (2*η)/exp 2 ≤ 1 := (div_le_one (exp_pos _)).mpr (exp_le_exp.mpr (by linarith))
  have l : (k:ℝ)*(N*A k n p η) ≤ m * listScale k n p := by
    have eq : (k:ℝ)*(N*A k n p η) = m * listScale k n p * (exp (2*η)/exp 2) := by
      unfold m
      rw [two_mul,exp_add,listScale,A,B,exp_neg]
      field_simp
    rw [eq]
    exact mul_le_of_le_one_right (by unfold m listScale; positivity) e
  have w : N*weightCost k n p η ≤ m/4 * weightScale k n p := by
    have eq : N*weightCost k n p η =
        m/4 * weightScale k n p * (exp (2*η)/exp 2) := by
      unfold m
      rw [two_mul,exp_add,weightScale,weightCost,B,loadCost,exp_neg]
      field_simp
      ring
    rw [eq]
    exact mul_le_of_le_one_right (by unfold m; positivity) e
  rw [div_le_iff₀ (by linarith)]
  refine (mul_le_mul l w (by unfold weightCost loadCost; positivity)
    (by unfold m listScale; positivity)).trans ?_
  have t : m^2 ≤ M^2 := pow_le_pow_left₀ (by positivity) lo 2
  have z : 0 ≤ M := by linarith only [many]
  linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg m),t,z,
    mul_le_mul_of_nonneg_left many z]

end Response.Regular.Residual
