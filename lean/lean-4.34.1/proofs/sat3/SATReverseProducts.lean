module

public import SATReverseBillingSandwich
public import SATReverseOracleMoment
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


theorem cost_limit (n : ℕ) : Tendsto (fun d=>cost d n) atTop (𝓝 0) := by
  simpa only [cost,residualBill,add_zero,mul_zero] using
    (residual_error.const_mul ((n:ℝ)+1)).add
      ((gap_limit.add gap_limit).const_mul (2*((n:ℝ)+1)))

theorem products_actual : Products := by
  intro m ε hε
  have hs := scale_pos m
  let δ := ε / (6*scale m)
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨δ,hδ,?_⟩
  have hsmall : ∀ᶠ d in atTop,∀ n j : Fin (m+1),
      cost d n.val + shapeBill d n.val j.val < ε/4 := by
    refine eventually_all.mpr fun n=>eventually_all.mpr fun j=>?_
    have ht := (cost_limit n.val).add (shapeBill_limit n.val j.val)
    rw [add_zero] at ht
    exact ht.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hsmall] with d hd
  intro Γ h K he ν κ hv hc n j hn hj
  have hs₁ : scale n ≤ scale m := by
    have hnm : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_left (by linarith only [hnm]) (inv_nonneg.mpr baseMiss_pos.le)
  have hs₂ : 3*scale n*δ ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs₁ (by norm_num : (0:ℝ)≤3)) hδ.le).trans_eq ?_
    dsimp [δ]
    rw [←mul_div_assoc]
    apply (div_eq_iff (by positivity : (6:ℝ)*scale m ≠ 0)).mpr
    ring
  have hd' : cost d n + shapeBill d n j < ε/4 :=
    hd ⟨n,Nat.lt_succ_of_le hn⟩ ⟨j,Nat.lt_succ_of_le hj⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp (decision_sandwich h K n j he)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (right_bill hc n j)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (left_bill hv n j)
  exact abs_le.mpr ⟨by linarith only [hd',hs₂,h₁,h₄,h₅],by linarith only [hd',hs₂,h₂,h₃,h₆]⟩

#print axioms products_actual
end Response.SATModel.ReverseReport.Cavity
