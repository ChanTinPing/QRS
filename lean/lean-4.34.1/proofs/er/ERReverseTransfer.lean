module

public import ERReverseOutside
public import ERReverseMax
@[expose] public section

/-! The transmission estimate after averaging the incoming letter.
The ordinary prior on the new forward half is recovered exactly. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

def colourInput (b c : Fin k) (i : Fin n) (h : Fin n → H.J) (w : Word k n) :=
  missed {b,c} (without w i) * colourCharge hd hk H Γ c (h i,w i)

theorem colourInput_avg (b c : Fin k) (ne : b ≠ c) (i : Fin (n+1)) (h : Fin (n+1) → H.J)
    (u : Inputs (n+1)) :
    avg (product hk u) (colourInput hd hk H Γ b c i h) =
      inputValue hk H (colourCharge hd hk H Γ c) (h i) (u i) *
        avoiding k 2 (inputs (tail i u)) := by
  rw [product_drop hk u i]
  unfold inputValue
  rw [← scale_right]
  apply congrArg (avg _)
  funext a
  simp only [colourInput,without_put]
  simp only [put,Fin.insertNth_apply_same,scale_right,product_eval,all_missed hk]
  simp [ne,mul_comm]

theorem colourInput_bound {P : ER.Law} (mix : Mixture H.ν H.U P)
    (b c : Fin k) (ne : b ≠ c) (i : Fin (n+1)) :
    raw H.ν H.U (fun h => freeBill hk (colourInput hd hk H Γ b c i h)) ≤
      2 * (colourMean hd hk H Γ c * outsideCost k P n) := by
  unfold colourMean
  rw [← inputValue_price hk H mix i,← raw_scale]
  refine raw_mono _ _ (fun h => free_cont hk _) (fun h => continuous_const.mul
    (((inputValue_cont hk H _ (h i)).comp (continuous_apply i)).mul
      ((fee_cont hk).comp (tail_cont i)))) ?_
  intro h u
  dsimp only [freeBill,exteriorFee]
  rw [colourInput_avg hd hk H Γ b c ne,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (z_pos hk u) (z_pos hk (tail i u))]
  have nn : 0 ≤ inputValue hk H (colourCharge hd hk H Γ c) (h i) (u i) :=
    Probe.nonneg _ fun _ => colour_nn _ _ _ _ _ _
  exact (mul_le_mul_of_nonneg_left (z_tail hk u i)
    (mul_nonneg nn (avoiding_bounds hk _ (inputs_mem _)).2.1)).trans_eq (by ring)

theorem childFee_bound {P : ER.Law} (mix : Mixture H.ν H.U P)
    (b : Fin k) (i : Fin (n+1)) :
    raw H.ν H.U (fun h => freeBill hk (fun w => childFee hd hk H Γ b h w i)) ≤
      2 * (colourTotal hd hk H Γ * outsideCost k P n) := by
  let F (c : Fin k) (h : Fin (n+1) → H.J) := freeBill hk (colourInput hd hk H Γ b c i h)
  have he (h u) : freeBill hk (fun w => childFee hd hk H Γ b h w i) u =
      ∑ c ∈ univ.erase b, F c h u :=
    free_sum hk _ (fun c => colourInput hd hk H Γ b c i h) u
  rw [show (fun h => freeBill hk (fun w => childFee hd hk H Γ b h w i)) =
    (fun h u => ∑ c ∈ univ.erase b, F c h u) from funext fun h => funext (he h),
    raw_sum H.ν H.U _ F (fun _ _ => free_cont hk _)]
  refine (sum_le_sum (fun c hc => colourInput_bound hd hk H Γ mix b c
    (mem_erase.mp hc).1.symm i)).trans ?_
  rw [← mul_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => colourMean_nn _ _ _ _ _))
    (outside_nonneg hk P _)) (by norm_num)

#print axioms childFee_bound
end Response.ERLower.WordKernel
