module

public import Response.ER.RawPower
public import Response.ER.Mean
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay
variable {n k : ℕ} [Nontrivial (Fin n)]

theorem dilute {t ρ z : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ ρ) (hz : 1 ≤ z)
    {f : ℕ → ℝ} (ha : Antitone f) (hn : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ 1)
    {b : ℝ} (hb : HasSum (fun i => poissonMass t i * (ρ^i * f i)) b) (a : ℕ) :
    exp (t*(ρ-1)) * f a ≤ b + exp (t*(ρ*z-1)) * exp (-(a*log z)) := by
  apply hasSum_le _ ((poisson_pgf t ρ).mul_right (f a))
    (hb.add ((poisson_pgf t (ρ*z)).mul_right (exp (-(a*log z)))))
  intro i
  have h : 0 ≤ poissonMass t i := by unfold poissonMass; positivity
  have hz0 : 0 < z := by linarith
  simp only [mul_pow,mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hi : i ≤ a
  · exact le_trans (ha hi) (le_add_of_nonneg_right (by positivity))
  apply le_trans (hu a)
  apply le_trans _ (le_add_of_nonneg_left (hn i))
  rw [Real.exp_neg,exp_natCast_mul,exp_log hz0,← div_eq_mul_inv]
  exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ hz (by omega))

theorem flow_lower {d z : ℝ} (hd : 0 ≤ d) (hz : 1 ≤ z) (a k n : ℕ) [Nontrivial (Fin n)] :
    H (draw (Fin n)) (win (Fin k) 0) a ∅ ≤
    coin (pairs n) (1-exp (-(d/n))) (Response.ER.good k) +
      exp ((n:ℝ)*d/2*(z-1) - a*log z) := by
  have hn : 0 < n := Fintype.card_fin n ▸ Fintype.card_pos
  have hn' : 0 < (n:ℝ) := by positivity
  let t := (n:ℝ)*d/2
  let f (i : ℕ) := H (draw (Fin n)) (win (Fin k) 0) i ∅
  have hs := flow_apply t (edgeAction k (uniform n)) (payoff (Fin n) k 0) (initial univ)
  have he : legal k (∅ : Edges n) = univ := by ext; simp [mem_legal]
  unfold t at hs
  rw [graph_flow hn hd] at hs
  rw [← he] at hs
  simp only [action_raw,raw_exact] at hs
  have hv := dilute (by positivity : 0 ≤ (n:ℝ)*d/2) (rho_pos (V := Fin n)).le hz
    (f := f) (fun _ _ h => H_anti _ _ (shrinking _ _) h ∅)
    (fun i => H_nonneg _ _ (win_low _ _) i ∅) (fun i => H_le _ _ (win_high _ _) i ∅) hs a
  have hr : (n:ℝ)*d/2*(rho (Fin n)-1) = -(d/2) := by
    rw [rho,Fintype.card_fin]; field_simp; ring
  have hr' : (n:ℝ)*d/2*(rho (Fin n)*z-1) ≤ -(d/2)+(n:ℝ)*d/2*(z-1) := by
    rw [rho,Fintype.card_fin]
    field_simp
    nlinarith
  rw [hr] at hv
  apply le_of_mul_le_mul_left _ (exp_pos (-(d/2)))
  rw [mul_add]
  apply hv.trans
  apply add_le_add le_rfl
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [hr']
end Response.ER.Delay
