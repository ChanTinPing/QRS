module

public import Response.Regular.LowAverage
public import Response.Regular.TwinMoments
@[expose] public section

open Real Finset Filter Topology Equiv
noncomputable section
namespace Response.Regular.Low

theorem single_rate {k n N : ℕ} {p c ε x : ℝ} (g : FixedInput (Fin k) n p)
    {V E : Type} [Fintype V] [Fintype E] (φ : E × Bool ≃ V × Fin (n+1)) (h : Fintype.card V = N)
    (first : c * (Z p k (n+1)^N * exp (N*(-ε))) ≤ q p k^Fintype.card E*x) :
    c * exp (N*(rate k (n+1) p-ε)) ≤ x := by
  have z := g.star_pos
  have q0 := g.qpos
  rw [Fintype.card_fin] at z q0
  have e : (Fintype.card E:ℝ)*2 = N*((n+1:ℕ):ℝ) := by
    have u := Fintype.card_congr φ
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin,h] at u
    exact_mod_cast u
  apply (mul_le_mul_iff_right₀ (pow_pos q0 (Fintype.card E))).mp
  refine Eq.trans_le ?_ first
  rw [mul_left_comm,← exp_log (pow_pos q0 (Fintype.card E)),← exp_log (pow_pos z N),
    ← exp_add,← exp_add,log_pow,log_pow]
  unfold rate
  congr 2
  linarith only [congrArg (fun t => t * log (q p k)) e]

end Response.Regular.Low
