module

public import SATMidProjection
public import SATMidWeights
@[expose] public section

/-! The real conjugations are dominated by the actual rounded count
energy. This comparison does not impose any variance cap. -/

noncomputable section
namespace Response.SATSign.Middle
open SAT Finset
open scoped RealInnerProductSpace
local notation "P" => SATModel.Boundary.prior

theorem energy_nn (z : Space) (k : ℕ) : 0 ≤ energy z k :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_sum (z : Space) : HasSum (energy z) (‖z‖^2) := by
  rw [← real_inner_self_eq_norm_sq]
  refine (grouped_inner z z).congr_fun fun k => ?_
  simp only [energy,sq]

theorem Mix.undo_sum {n : ℕ} (m : Mix n) (z : Space) :
    HasSum (fun k => energy z k / m.level k) (‖m.undo.act z‖^2) := by
  refine (energy_sum _).congr_fun fun k => ?_
  rw [energy,energy,Finset.sum_div]
  apply sum_congr rfl
  intro t ht
  rw [Mult.coord,index_degree ht,mul_pow]
  change _ = ((Real.sqrt (m.level k))⁻¹)^2 * _
  rw [inv_pow,Real.sq_sqrt (m.level_pos k).le,div_eq_mul_inv,mul_comm]

def l₂ (k : ℕ) := (nullL2Units (k+2):ℝ)/nullVarianceScale
def l₃ (k : ℕ) := (nullL3Units (k+2):ℝ)/nullVarianceScale

theorem l₂_lo (k : ℕ) : 0.01 ≤ l₂ k :=
  (show (0.01:ℝ) ≤ 0.014 by norm_num).trans (nullL2_floor _)

theorem l₃_lo (k : ℕ) : 0.01 ≤ l₃ k :=
  (show (0.01:ℝ) ≤ 0.069 by norm_num).trans (nullL3_floor _)

theorem rounded_sum (z : Space) {L : ℕ → ℝ} (hL : ∀ k, 0.01 ≤ L k) :
    Summable (fun k => energy z k / L k) := by
  refine Summable.of_nonneg_of_le (fun k => div_nonneg (energy_nn z k)
    ((show (0:ℝ) ≤ 0.01 by norm_num).trans (hL _))) ?_ ((energy_sum z).summable.div_const 0.01)
  exact fun k => div_le_div_of_nonneg_left (energy_nn z k) (by norm_num) (hL k)

variable {ν : ChannelLaw} {z w : Space}

theorem count_eq (hcal : Calibrated P ν) (hz : z ∈ central) (hw : w ∈ off)
    (he : input hcal = z+w) (k : ℕ) :
    nullCountEnergy ν (k+2) = energy z k / l₂ k + energy w k / l₃ k := by
  have ha (t : ℕ) : root (k+2-t-2,t) * nullSquaredDefect ν (k+2-t-2,t) =
      input hcal (index k t) := by
    rw [show k+2-t-2=k-t by omega]
    rfl
  have h₁ : nullCountEnergy ν (k+2) =
      (energy (input hcal) k - axisCoeff (input hcal) k ^ 2) / l₃ k +
        axisCoeff (input hcal) k ^ 2 / l₂ k := by
    let f (t : ℕ) := root (k+2-t-2,t)*nullSquaredDefect ν (k+2-t-2,t)
    change ((∑ t ∈ range (k+1), f t ^ 2) - (∑ t ∈ range (k+1), eta k t * f t) ^ 2) /
      l₃ k + (∑ t ∈ range (k+1), eta k t * f t) ^ 2 / l₂ k = _
    simp only [f,ha,energy,axisCoeff]
  rw [h₁,he,energy_add hz hw,axisCoeff_sq hz hw,add_sub_cancel_left,add_comm]

theorem count_total (hcal : Calibrated P ν) (hz : z ∈ central) (hw : w ∈ off)
    (he : input hcal = z+w) :
    ‖plan₂.undo.act z‖^2 + ‖plan₃.undo.act w‖^2 ≤
      ∑' k, nullCountEnergy ν (k+2) := by
  have h := (plan₂.undo_sum z).add (plan₃.undo_sum w)
  rw [← h.tsum_eq]
  simp_rw [count_eq hcal hz hw he]
  apply h.summable.tsum_le_tsum _ ((rounded_sum z l₂_lo).add (rounded_sum w l₃_lo))
  intro k
  exact add_le_add (div_le_div_of_nonneg_left (energy_nn z k)
      ((show (0:ℝ) < 0.01 by norm_num).trans_le (l₂_lo _)) (level₂ k))
    (div_le_div_of_nonneg_left (energy_nn w k)
      ((show (0:ℝ) < 0.01 by norm_num).trans_le (l₃_lo _)) (level₃ k))

end Response.SATSign.Middle
