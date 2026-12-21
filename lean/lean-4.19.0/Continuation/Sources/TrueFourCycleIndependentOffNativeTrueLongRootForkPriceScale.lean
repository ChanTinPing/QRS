module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkNativeHarmonicTail
public import TrueFourCycleIndependentOffNativeTrueLongRootForkPhysicalResidualPower
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators Topology
noncomputable section

theorem off_long_root_grid_price_scale
    (N i : ℕ) (hn : 12≤N) (hi : i≤lowerCommonSteps N)
    (C γ : ℝ) (hC : 0≤C) :
    C*(N:ℝ)^(-γ)/(Real.sqrt (wheelCutDensity N (lowerCommonM₀ N) i))≤
      offLongRootNativeHarmonic C γ N i := by
  let M := lowerCommonM₀ N
  let m := M-3*(i:ℝ)
  let p := m/M
  have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  obtain ⟨hm₁,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hmin : 0<M-3*(lowerCommonSteps N:ℝ) :=
    (Real.rpow_pos_of_pos hN _).trans_le (by simpa [M,lowerCommonM₀,lowerCommonSteps] using hm₁)
  have hi' : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi
  have hm : 0< m := by unfold m; linarith
  have hM : 0<M := by dsimp [m] at hm; linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hp : 0<p := div_pos hm hM
  have hD : wheelCutDensity N (lowerCommonM₀ N) i=(N:ℝ)*p^2 := by rfl
  rw [hD,Real.sqrt_mul hN.le,Real.sqrt_sq hp.le]
  have hM₂ : M≤(N:ℝ)^2 := by
    rw [show M=(N.choose 2:ℝ) by unfold M; rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose],
      Nat.cast_choose_two]
    nlinarith only [hN]
  have hSqrt : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.2 hN
  have hPower : (N:ℝ)^2=(N:ℝ)^(3/2:ℝ)*Real.sqrt (N:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hN,show (3/2:ℝ)+1/2=2 by norm_num,Real.rpow_two]
  have hKey : M/Real.sqrt (N:ℝ)≤(N:ℝ)^(3/2:ℝ) :=
    (div_le_iff₀ hSqrt).mpr (hM₂.trans_eq hPower)
  have hExp : C*(N:ℝ)^(-γ)/(Real.sqrt (N:ℝ)*p)=
      (M/Real.sqrt (N:ℝ))*(C*(N:ℝ)^(-γ))/m := by
    unfold p
    field_simp [hSqrt.ne',hM.ne',hm.ne']
    ring
  rw [hExp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKey (by positivity)) hm.le

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
