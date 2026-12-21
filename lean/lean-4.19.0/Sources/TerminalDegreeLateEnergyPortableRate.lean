module

public import TerminalDegreeLateEnergyPortableRows
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Filter Topology
open scoped Topology
noncomputable section

/-- The late wedge error conversion keeps the actual density calibration
separate from the relative collision estimate. -/
theorem late_degree_arbitrary_cut_wedge_rate
    (η q δ C : ℝ) (hadm : 57*η<δ) (hq : 1/2+2*η-δ<q)
    (E : ℕ→ℝ)
    (herr : ∀ᶠ n : ℕ in atTop,
      0≤E n ∧ E n≤ C*((n:ℝ)^(-q+2*η)+(n:ℝ)^(57*η-1/2))/(n:ℝ)) :
    Tendsto (fun n : ℕ=>(n:ℝ)^3*E n/(n:ℝ)^(3/2+δ)) atTop (𝓝 0) := by
  let r₁ : ℝ := -q+2*η+1/2-δ
  let r₂ : ℝ := 57*η-δ
  have h₁ : r₁<0 := by dsimp [r₁]; linarith
  have h₂ : r₂<0 := sub_neg.mpr hadm
  have hPow (s : ℝ) (hs : s<0) : Tendsto (fun n : ℕ=>(n:ℝ)^s) atTop (𝓝 0) := by
    simpa only [neg_neg,Function.comp_def] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr hs)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hT := (((hPow r₁ h₁).add (hPow r₂ h₂)).const_mul C)
  rw [add_zero,mul_zero] at hT
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
  · filter_upwards [herr] with n hn
    exact div_nonneg (mul_nonneg (by positivity) hn.1) (by positivity)
  · filter_upwards [herr,eventually_gt_atTop (0:ℕ)] with n hn hpos
    let x : ℝ := n
    have hx : 0<x := by dsimp [x]; exact_mod_cast hpos
    have hc := mul_le_mul_of_nonneg_left hn.2 (show 0≤x^3 by positivity)
    have H := div_le_div_of_nonneg_right hc (show 0≤x^(3/2+δ:ℝ) by positivity)
    refine H.trans_eq ?_
    change x^3*(C*(x^(-q+2*η)+x^(57*η-1/2))/x)/x^(3/2+δ:ℝ)=C*(x^r₁+x^r₂)
    calc
      _ = C*(x^(-q+2*η)+x^(57*η-1/2))*(x^2/x^(3/2+δ:ℝ)) := by field_simp [hx.ne']; ring
      _ = _ := by
        rw [←Real.rpow_natCast x 2,←Real.rpow_sub hx]
        dsimp [r₁,r₂]
        rw [mul_assoc,add_mul,←Real.rpow_add hx,←Real.rpow_add hx]
        congr 3 <;> ring

#print axioms late_degree_arbitrary_cut_wedge_rate
end
end JSP960.TerminalDegreeAdaptive
