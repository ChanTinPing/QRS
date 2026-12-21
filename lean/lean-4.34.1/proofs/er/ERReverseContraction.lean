module

public import ERReverseTransfer
@[expose] public section

/-! No boundary limit is needed for letters. Averaging one step
already multiplies their total charge by a factor at most one half. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

variable {P : ER.Law} (mix : Mixture H.ν H.U P)

include mix in
theorem colourFee_bound (b : Fin k) (v : Z l) :
    raw H.ν H.U (fun h => freeBill hk (colourFee hd hk H Γ b v h)) ≤
      2 * colourTotal hd hk H Γ * ((v.val:ℝ) * outsideCost k P (v.val-1)) := by
  let F (i : Fin v.val) (h : Fin v.val → H.J) :=
    freeBill hk (fun w => childFee hd hk H Γ b h w i)
  have he (h u) : freeBill hk (colourFee hd hk H Γ b v h) u = ∑ i, F i h u :=
    free_sum hk _ (fun i w => childFee hd hk H Γ b h w i) u
  rw [show (fun h => freeBill hk (colourFee hd hk H Γ b v h)) =
    (fun h u => ∑ i, F i h u) from funext fun h => funext (he h),
    raw_sum H.ν H.U _ F (fun _ _ => free_cont hk _)]
  refine le_trans (b:=∑ _ : Fin v.val, 2 * (colourTotal hd hk H Γ *
    outsideCost k P (v.val-1))) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    unfold F
    rcases v with ⟨m,hm⟩
    cases m with
    | zero => exact Fin.elim0 i
    | succ m => exact childFee_bound hd hk H Γ mix b i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

include mix in
theorem colour_bound (win : SoftWindow ((k:ℝ)-1) d) (small : wild P ≤ 1/((k:ℝ)-1))
    (cut : 1/2 ≤ normalizer d l) (fallback : Posterior (Letters hd hk H))
    (hs : Stationary hk H.ν H.U hd H.build) (cal : Calibrated Γ (priorTag hd hk H))
    (fix : Γ.toMeasure = macroUpdate hd (actual hd hk H) (reflectTag hd hk H) fallback Γ) :
    colourTotal hd hk H Γ ≤ 96 * k * ((k:ℝ)+1) * spread H := by
  let T := colourTotal hd hk H Γ
  let v := 6*d/((k:ℝ)-1)^3
  have nn : 0 ≤ T := colourTotal_nn hd hk H Γ
  have h (b : Fin k) : colourMean hd hk H Γ b ≤
      2 * (2 * T * v) + 48 * (((k:ℝ)+1) * spread H) := by
    refine (colourMean_step hd hk H Γ fallback hs cal fix b).trans (add_le_add
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
    refine (forward_sum hd hk H _ (colourFee_nn hd hk H Γ b)).trans
      ((Probe.mono _ (colourFee_bound hd hk H Γ mix b)).trans ?_)
    rw [Probe.scale]
    exact mul_le_mul_of_nonneg_left (shifted_outside hd cut win small) (by positivity)
  have small' : 4*k*v ≤ 1/2 := by
    unfold v
    have eq : 24*d/((k:ℝ)-1)^3 = 4*(6*d/((k:ℝ)-1)^3) := by ring
    have bound := subcritical win
    rw [eq] at bound
    linarith only [bound]
  have pay := sum_le_sum (s:=univ) (fun b _ => h b)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at pay
  change T ≤ _ at pay ⊢
  linarith only [pay,mul_le_mul_of_nonneg_right small' nn]

#print axioms colour_bound
end Response.ERLower.WordKernel
