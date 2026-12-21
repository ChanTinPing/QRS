module

public import Response.Regular.PrunedSecond
@[expose] public section

open Real Finset Filter Topology Equiv
open scoped Classical
noncomputable section
namespace Response.Regular.Low
variable {I : Type} [Fintype I] [DecidableEq I]

theorem survival (X : Perm I → ℝ) (P : Perm I → Prop) [DecidablePred P]
    (ok : ∀ i, X i ≠ 0 → P i) {r : ℝ} (pos : 0 < permAvg X)
    (bd : permAvg (fun i => (X i)^2) ≤ exp r * (permAvg X)^2) :
    exp (-r) ≤ permAvg (fun i => if P i then 1 else 0) := by
  let f := fun i => if P i then (1:ℝ) else 0
  have a (i) : f i * X i = X i := by
    by_cases h : X i = 0
    · simp [h]
    simp [f,ok i h]
  have b (i) : f i ^ 2 = f i := by unfold f; split <;> norm_num
  have c := sum_mul_sq_le_sq_mul_sq univ f X
  simp only [a,b] at c
  have s : permAvg X ^ 2 ≤ permAvg f * permAvg (fun i => X i ^ 2) := by
    unfold permAvg
    rw [div_pow,div_mul_div_comm,sq (Fintype.card (Perm I):ℝ)]
    exact div_le_div_of_nonneg_right c (by positivity)
  have z : 0 ≤ permAvg f := div_nonneg (sum_nonneg fun _ _ => by unfold f; split <;> norm_num)
    (by positivity)
  have v := s.trans (mul_le_mul_of_nonneg_left bd z)
  rw [← mul_assoc] at v
  have e := (mul_le_mul_iff_left₀ (sq_pos_of_pos pos)).mp
    (show 1*permAvg X^2 ≤ permAvg f*exp r*permAvg X^2 from (one_mul _).trans_le v)
  rw [exp_neg,← one_div]
  exact (div_le_iff₀ (exp_pos _)).mpr e

end Response.Regular.Low
