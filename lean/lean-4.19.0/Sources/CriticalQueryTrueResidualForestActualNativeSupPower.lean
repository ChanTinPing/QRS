module

public import CriticalQueryTrueResidualForestActualOriginalNativeHostCaps
public import CriticalQueryTrueResidualForestActualOriginalHoleSpectral
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable FIFO JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open scoped Topology Classical
noncomputable section

theorem native_original_terminal_degree_sup_power :
    ∃ β > (0:ℝ), β≤1/100 ∧ ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
      let G := terminalSampleHost n z
      let r := √(n:ℝ)
      let D := FixedRawHostWindow.mean G
      terminalHostDegreeBad n z=false →
      ∀ x, |degreeReal G x-D|≤r^(1-β) := by
  let a := terminalUniformDegreeExponent
  let β := min a (1/100:ℝ)
  have ha : 0<a := terminalUniformDegreeExponent_pos
  have hβ : 0<β := lt_min ha (by norm_num)
  have hβ1 : β≤1/100 := min_le_right _ _
  have hAbs := eventual_const_rpow_absorption (c:=16) (a:=(1:ℝ)/2-a) (b:=(1-β)/2)
    (by have hh : β≤a := min_le_left _ _; linarith only [hh,ha])
  refine ⟨β,hβ,hβ1,?_⟩
  filter_upwards [hAbs,terminal_host_degree_radius_small (1/32) (by norm_num),
    eventually_ge_atTop (1:ℕ)] with n hAbs hκ hn
  intro z
  dsimp only
  intro hG x
  let S := nativeDegreeScale n
  let κ := terminalHostDegreeRadius n
  let r := √(n:ℝ)
  let G := terminalSampleHost n z
  let D := FixedRawHostWindow.mean G
  have hn0 : 0<n := by omega
  have hnPos : 0<(n:ℝ) := Nat.cast_pos.mpr hn0
  have hr0 : 0<r := Real.sqrt_pos.mpr hnPos
  have hSR : S≤r := by
    unfold S nativeDegreeScale r
    apply Real.sqrt_le_sqrt
    linarith only [hnPos]
  have hκ0 : 0≤κ := by unfold κ terminalHostDegreeRadius; positivity
  have hD := terminal_host_degree_gate_extract hn0 z hG (hκ.trans (by norm_num))
  have hX := terminal_host_degree_relative_extract n z hG κ le_rfl x
  change (1-κ)*S≤D ∧ D≤(1+κ)*S ∧ _ at hD
  change (1-κ)*S≤degreeReal G x ∧ degreeReal G x≤(1+κ)*S at hX
  have hE : |degreeReal G x-D|≤2*κ*S := by
    apply abs_le.mpr
    constructor <;> linarith only [hD.1,hD.2.1,hX.1,hX.2]
  refine (hE.trans (mul_le_mul_of_nonneg_left hSR (by positivity : 0≤2*κ))).trans ?_
  unfold κ terminalHostDegreeRadius r
  change 2*(8*(n:ℝ)^(-a))*√(n:ℝ)≤√(n:ℝ)^(1-β)
  rw [native_sqrt_power_to_population,Real.sqrt_eq_rpow,
    show 2*(8*(n:ℝ)^(-a))*(n:ℝ)^(1/2:ℝ)=16*((n:ℝ)^(-a)*(n:ℝ)^(1/2:ℝ)) by ring,
    ←Real.rpow_add hnPos,add_comm (-a),sub_eq_add_neg] 
  exact hAbs

#print axioms native_original_terminal_degree_sup_power
end
end JSP960.CriticalQuery.FixedSample
