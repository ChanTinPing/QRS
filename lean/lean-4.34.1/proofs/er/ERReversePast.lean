module

public import ERReverseShell
public import Response.ERLower.ReverseTest
@[expose] public section

/-! All discrepancies due solely to a changed reverse bare history
are paid by the spread of the scalar in its forward history. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) {P : ER.Law}

theorem past_bound (fixed : Fixed hk hd P l)
    (win : SoftWindow ((k:ℝ)-1) d) (small : wild P ≤ 1/((k:ℝ)-1))
    (cut : 1/2 ≤ normalizer d l) (D : ℕ)
    (Γ : Channel (Letters hd hk (tree hk hd P l D)))
    (fallback : Posterior (Letters hd hk (tree hk hd P l D)))
    (cal : Calibrated Γ (priorTag hd hk (tree hk hd P l D)))
    (fix : Γ.toMeasure = macroUpdate hd (actual hd hk (tree hk hd P l D))
      (reflectTag hd hk (tree hk hd P l D)) fallback Γ) :
    totalCharge hd hk (tree hk hd P l D) Γ (Gauge.root _) ≤
      704 * ((k:ℝ)+1)^2 * spread (tree hk hd P l D) := by
  let H := tree hk hd P l D
  let T (r : ℕ) := totalCharge hd hk H Γ (osc hd hk P l D r)
  let c := 176 * ((k:ℝ)+1)^2 * spread H
  have nc : 0 ≤ c := mul_nonneg (by positivity) (spread_range H).1
  have h (r : ℕ) (hr : r ∈ range D) : T r - T (r+1) ≤ c*2*(1/2:ℝ)^r := by
    have e := mem_range.mp hr
    have q := total_step hd hk H Γ fallback (tree_exact hk hd fixed D).2 cal fix
      _ _ (osc_next hd hk P D r e)
    have est := mul_le_mul_of_nonneg_left (shell_geometric hd hk fixed win small cut D r e.le) nc
    change T r ≤ T (r+1) + c * _ at q
    linarith only [q,est]
  have bd := sum_past_one_side (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by positivity)
    D (fun r => T r - T (r+1)) h
  have endT : T D = 0 := by
    refine sum_eq_zero fun a _ => ?_
    have e : bareCharge hd hk H Γ a a.2.1 = 0 := charge_self _ _ _ _ _
    rw [shellCharge,osc_terminal hd hk P D _ _ e,mul_zero]
  rw [sum_range_sub',endT,sub_zero] at bd
  refine le_trans (show totalCharge hd hk H Γ (Gauge.root _) ≤ T 0 by unfold T; rw [osc]) ?_
  exact bd.trans_eq (by unfold c H; ring)

#print axioms past_bound
end Response.ERLower.WordKernel
