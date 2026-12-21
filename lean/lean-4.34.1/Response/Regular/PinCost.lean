module

public import Response.Regular.PinScaleBound
public import Response.Regular.TestedEndpoints
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}

def pinCost (p : ℝ) (d : ℕ) (T : Labels C → Labels C → ℝ) (a : Labels C) (z : ℝ) :=
  let R := starRule (Fin (d+1)) a.1
  let S := starRule (Fin (d+1)) a.2
  let A := siteSum R S Prod.fst Prod.snd (fun _ b _ _ => letterBase p a b)
  let B := siteSum R S Prod.fst Prod.snd (fun _ b => slotShift p T a b)
  ∑ u ∈ R.states, ∑ v ∈ S.states, |R.coeff u * S.coeff v *
    twiceMarked Finset.univ (A u v) (B u v) z|

theorem pin_cost_bound (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (T : Labels C → Labels C → ℝ) (a : Labels C)
    (scale : 0 ≤ pinScale p d a ∧ pinScale p d a ≤ 512*(Fintype.card C:ℝ)^(pairDegree a)) :
    let F := starPath (centres (d:=d)) wordPorts (pairedLaw p) T a
    F 0 = 1 → 0 < F 1 →
    ∃ z ∈ Set.Ioo (0:ℝ) 1, log (F 1) - deriv F 0 ≤
      256*(Fintype.card C:ℝ)^(pairDegree a)*pinCost p d T a z := by
  intro F f h
  obtain ⟨z,q,e⟩ := star_pin_remainder (d:=d) hp hq T a
  refine ⟨z,q,?_⟩
  have m : 2*(F 1 - F 0 - deriv F 0) ≤
      512*(Fintype.card C:ℝ)^(pairDegree a)*pinCost p d T a z := by
    unfold F
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ scale.1)
      (mul_le_mul_of_nonneg_right scale.2 (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _))
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => le_abs_self _
  rw [f] at m
  linarith only [m,log_le_sub_one_of_pos h]

end Response.Regular
