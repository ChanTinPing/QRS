module

public import Response.Regular.WordMargins
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

def cellScale (k η : ℝ) := 4*η/(k*log k)

theorem cell_gap {k η μ : ℝ} (hk : 0 < k) (l : 4 ≤ log k) (e : 0 < η)
    (h : log k ^ 2 / k ≤ η^2) (m : 0 < μ) (b : μ ≤ 4/k^2) :
    μ ≤ cellScale k η ∧ log k / 2 ≤ log (cellScale k η / μ) := by
  have u : 0 < log k := by linarith
  have g : exp (log k/2)*log k ≤ η*k := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,sq,← exp_add,add_halves,exp_log hk]
    rw [div_le_iff₀ hk] at h
    nlinarith [mul_le_mul_of_nonneg_left h hk.le]
  have a : exp (log k/2)*μ ≤ cellScale k η := by
    refine le_trans (mul_le_mul_of_nonneg_left b (exp_pos _).le) ?_
    unfold cellScale
    field_simp
    linarith
  refine ⟨le_trans ?_ a,?_⟩
  · exact le_mul_of_one_le_left m.le (one_le_exp_iff.mpr (by positivity))
  · rw [le_log_iff_exp_le (div_pos (by unfold cellScale; positivity) m)]
    exact (le_div_iff₀ m).mpr a

theorem cell_cap {k η : ℝ} (hk : 0 < k) (u : 0 < log k) :
    log k/2 * cellScale k η = 2*η/k := by
  unfold cellScale
  field_simp
  ring

variable {C : Type*} [Fintype C]

theorem port_bounds {p : ℝ} {n : ℕ}
    (hk : 0 < (Fintype.card C:ℝ)) (bl : Balanced (Fintype.card C) n p) (a : Option C) :
    portMass p a ≤ 2/(Fintype.card C:ℝ) := by
  rw [le_div_iff₀ hk,mul_comm]
  cases a with
  | some i => exact bl.1.2.trans (by norm_num)
  | none =>
    simp only [portMass,plantedLetter,rowScale,mul_one]
    exact bl.2.1.2.trans (by norm_num)

end Response.Regular
