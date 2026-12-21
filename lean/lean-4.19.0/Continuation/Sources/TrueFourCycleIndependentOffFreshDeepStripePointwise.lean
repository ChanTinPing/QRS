module

public import TrueFourCycleIndependentOffFreshDeepActualHostCalibration
public import TerminalDegreeNativeMovingStripeFeasible
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Filter Finset Asymptotics JSP960.BookPrivateCavity JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalDegreeAdaptive
open scoped Topology
noncomputable section

def offFreshDeepMovingStripe (n i : ℕ) : ℝ :=
  bflSignedWeight offDeepM 1 0 * sharedBFLζ n offDeepM offDeepGamma i

theorem off_fresh_deep_stripe_pointwise (n : ℕ) (hn : 12≤n) (i : ℕ) (hi : i≤actualCut offDeepEta n) :
    let x := (n:ℝ)
    let h := sharedBFLD n i
    let δ := offFreshDeepMovingStripe n i
    let w := bflSignedWeight offDeepM 1 0
    1≤h ∧ h≤x ∧ 1/h≤1/√h ∧ 1/√h≤δ ∧
      δ=w*x^(1/(offDeepM:ℝ)-offDeepGamma)/√h ∧
      δ≤w*x^(1/(offDeepM:ℝ)-offDeepGamma-offDeepEta) := by
  intro x h δ w
  have hx1 : 1≤x := by unfold x; exact_mod_cast (show 1≤n by omega)
  have hx : 0<x := zero_lt_one.trans_le hx1
  have hC := wheel_integerCut_corridor hn (show 0≤offDeepEta by norm_num [offDeepEta])
    (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi
  have hLo : x^(2*offDeepEta)≤h := hC.2.2.1
  have hHi : h≤x := hC.2.2.2
  have hL : 1≤h := (Real.one_le_rpow hx1 (by norm_num [offDeepEta])).trans hLo
  have hh : 0<h := zero_lt_one.trans_le hL
  have hS0 : 0<√h := Real.sqrt_pos.mpr hh
  have hSelf : √h≤h := (Real.sqrt_le_iff).mpr ⟨hh.le,by nlinarith only [hL,sq_nonneg (h-1)]⟩
  have h1 : 1/h≤1/√h := div_le_div_of_nonneg_left (by norm_num) hS0 hSelf
  let κ := 1/(offDeepM:ℝ)-offDeepGamma
  have hw : 1≤w := by unfold w bflSignedWeight; exact one_le_pow₀ (by norm_num : (1:ℝ)≤3)
  have hκ : 0≤κ := by norm_num [κ,offDeepM,offDeepGamma]
  have hA : 1≤w*x^κ := by
    have hi1 := Real.one_le_rpow hx1 hκ
    simpa only [one_mul] using mul_le_mul hw hi1 (by norm_num : (0:ℝ)≤1) (zero_le_one.trans hw)
  have hp : 0<sharedBFLp n i := by
    have hi' := portableBFL_density_ceil hn hi (by norm_num [offDeepEta])
      (by norm_num [offDeepEta]) (show 1/(offDeepM:ℝ)≤offDeepEta by norm_num [offDeepM,offDeepEta])
    exact (Real.rpow_pos_of_pos hx _).trans_le hi'
  have hδ : δ=w*(x^κ/√h) := by
    unfold δ offFreshDeepMovingStripe
    rw [degree_gate_moving_stripe_factor n offDeepM i offDeepGamma (by omega)
      hp]
  rw [←mul_div_assoc] at hδ
  have hS : x^offDeepEta≤√h := by
    apply (Real.le_sqrt (Real.rpow_nonneg hx.le _) hh.le).mpr
    rw [←Real.rpow_mul_natCast hx.le,show offDeepEta*(2:ℕ)=2*offDeepEta by push_cast; ring]
    exact hLo
  have hδL : 1/√h≤δ := by rw [hδ]; exact div_le_div_of_nonneg_right hA hS0.le
  have hδU : δ≤w*x^(κ-offDeepEta) := by
    rw [hδ]
    refine (div_le_div_of_nonneg_left (mul_nonneg (zero_le_one.trans hw) (Real.rpow_nonneg hx.le _))
      (Real.rpow_pos_of_pos hx _) hS).trans_eq ?_
    rw [mul_div_assoc,←Real.rpow_sub hx]
  exact ⟨hL,hHi,h1,hδL,hδ,hδU⟩

#print axioms off_fresh_deep_stripe_pointwise
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
