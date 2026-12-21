module

public import TrueFourCycleIndependentOffShortGridPower
public import TerminalDegreeLateEnergyPortableMovingRows
public import TrueFourCycleIndependentOffSameCutStoppedGate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalDegreeAdaptive JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookJointSurvival.Timeline
noncomputable section

/-- The actual short-sector loss with the paper's displayed h and
moving stripe. Only the ordinary small width is used here; the
separate sharp signed-gradient input is not weakened. -/
theorem off_fresh_short_native_width_budget (N i : ℕ) (v : ℝ)
    (hN : 12≤N) (hi : i≤actualCut offDeepEta N) :
    let h := sharedBFLD N i
    let W := bflSignedWeight offDeepM 1 0
    (N:ℝ)^v/h + W*sharedBFLζ N offDeepM offDeepGamma i ≤
      (N:ℝ)^(v-2*offDeepEta)+W*(N:ℝ)^(-offDeepGamma) := by
  intro h W
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hh := (wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
    (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi).2.2.1
  change (N:ℝ)^(2*offDeepEta)≤h at hh
  have hW : 0≤W := by unfold W bflSignedWeight; positivity
  have hB := (portableBFL_zeta_bound (M:=offDeepM) (γ:=offDeepGamma)
    hN hi (show 0≤offDeepEta by norm_num [offDeepEta])
    (show offDeepEta≤1/2 by norm_num [offDeepEta])
    (show 1/(offDeepM:ℝ)≤offDeepEta by norm_num [offDeepEta,offDeepM])).2
  have hH : (N:ℝ)^v/h ≤ (N:ℝ)^(v-2*offDeepEta) := by
    calc
      _ ≤ (N:ℝ)^v/(N:ℝ)^(2*offDeepEta) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hN0.le _) (Real.rpow_pos_of_pos hN0 _) hh
      _ = _ := by rw [←Real.rpow_sub hN0]
  exact add_le_add hH (mul_le_mul_of_nonneg_left hB hW)

end
end JSP960.TrueFourCycle
