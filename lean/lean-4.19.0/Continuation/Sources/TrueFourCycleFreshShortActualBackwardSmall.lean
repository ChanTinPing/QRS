module

public import TrueFourCycleFreshShortBackwardsParentReentry
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Asymptotics JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Topology
noncomputable section

theorem off_fresh_short_actual_backward_small :
    ∀ᶠ N : ℕ in atTop,∀ i≤actualCut offDeepEta N,
      0<wheelCutDensity N (lowerCommonM₀ N) i ∧
      2*(N:ℝ)^(-offDeepA)*degreeGateNormHorizon (wheelCutDensity N (lowerCommonM₀ N) i)≤1 := by
  have hLog := ((isLittleO_log_rpow_atTop (show 0<offDeepA by norm_num [offDeepA])).bound
    (show 0<(1/4:ℝ) by norm_num))
  have hNat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hNat.eventually hLog,eventually_ge_atTop (12:ℕ)] with N hL hN
  intro i hi
  let D := wheelCutDensity N (lowerCommonM₀ N) i
  let S := degreeGateNormHorizon D
  have hN12 : (12:ℝ)≤N := by exact_mod_cast hN
  have hN0 : (0:ℝ)<N := by linarith
  obtain ⟨_,_,hDlo,hDup⟩ := wheel_integerCut_corridor hN
    (show 0≤offDeepEta by norm_num [offDeepEta])
    (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi
  have hD : 0<D := (Real.rpow_pos_of_pos hN0 _).trans_le hDlo
  have hComp : 1+2*D≤(N:ℝ)^2 := by
    change D≤(N:ℝ) at hDup
    nlinarith only [hDup,hN12,sq_nonneg ((N:ℝ)-3)]
  have hS : S≤Real.log (N:ℝ) := by
    change Real.log (1+2*D)/2≤Real.log (N:ℝ)
    have hh := Real.log_le_log (by positivity : 0<1+2*D) hComp
    rw [Real.log_pow,Nat.cast_ofNat] at hh
    linarith only [hh]
  have hLP : Real.log (N:ℝ)≤(1/4:ℝ)*(N:ℝ)^offDeepA := by
    have hN1 : (1:ℝ)≤N := by linarith
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hN1),
      abs_of_nonneg (Real.rpow_nonneg hN0.le offDeepA)] using hL
  have hProd : (N:ℝ)^(-offDeepA)*(N:ℝ)^offDeepA=1 := by
    rw [←Real.rpow_add hN0,neg_add_cancel,Real.rpow_zero]
  refine ⟨hD,?_⟩
  change 2*(N:ℝ)^(-offDeepA)*S≤1
  calc
    _ ≤ 2*(N:ℝ)^(-offDeepA)*((1/4:ℝ)*(N:ℝ)^offDeepA) :=
      mul_le_mul_of_nonneg_left (hS.trans hLP) (by positivity)
    _ = 1/2 := by rw [show 2*(N:ℝ)^(-offDeepA)*((1/4:ℝ)*(N:ℝ)^offDeepA) =
      (1/2:ℝ)*((N:ℝ)^(-offDeepA)*(N:ℝ)^offDeepA) by ring,hProd,mul_one]
    _ ≤ _ := by norm_num

#print axioms off_fresh_short_actual_backward_small
end
end JSP960.TrueFourCycle
