module

public import TrueFourCycleRestoreOrderedCoefficient
public import TrueFourCycleRestoreSingleGateGram
public import BookPrivateCavityStability
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival.Timeline
noncomputable section

theorem restore_forecast_relative_to_cut (n : ℕ) (hn : 12≤n)
    (c r : ℝ) (hr : 0≤r) (hr1 : r≤1) (hD : 1≤lowerCommonD n)
    (h : |c-restoreNominalCenter n|≤r*restoreNominalCenter n) :
    0≤c/benchmark (lowerCommonD n) 1 ∧
      |c/benchmark (lowerCommonD n) 1-t4CutP n|≤
        (2*r+(2*lowerCommonD n)⁻¹)*t4CutP n := by
  let D := lowerCommonD n
  let p := t4CutP n
  let q := benchmark D 1
  let θ := restoreNominalCenter n
  let x := (2*D)⁻¹
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hD0 : 0<D := by change 1≤D at hD; linarith
  have hp : 0<p := (restore_cut_fraction_bounds n hn).2.1
  have hθ : 0<θ := by
    rw [show θ=restoreNominalCenter n from rfl,restore_nominal_center_sqrt n (by omega)]
    positivity
  have hw : 0<2*D := by positivity
  have hx : 0<x := inv_pos.mpr hw
  have hx1 : x≤1 := (inv_le_one₀ hw).mpr (by linarith)
  have hq : 0<q := by
    unfold q benchmark
    positivity
  have hEqD : D=(n:ℝ)*p^2 := rfl
  have hScale : θ/q=p*Real.sqrt (1+x) := by
    have hY : Real.sqrt (2*D)=p*Real.sqrt (2*(n:ℝ)) := by
      rw [hEqD,show 2*((n:ℝ)*p^2)=(2*(n:ℝ))*p^2 by ring,
        Real.sqrt_mul (by positivity),Real.sqrt_sq_eq_abs,abs_of_pos hp,mul_comm]
    have hS := (Real.sqrt_pos.mpr (show 0<2*(n:ℝ) by positivity)).ne'
    have hy : 1+2*D=(2*D)*(1+x) := by
      dsimp [x]
      field_simp [hw.ne']
      ring
    unfold q benchmark θ
    rw [restore_nominal_center_sqrt n (by omega),mul_one,hy,
      Real.sqrt_mul hw.le,hY]
    field_simp [hS,(Real.sqrt_pos.mpr (show 0<1+x by linarith)).ne',hp.ne']
    ac_rfl
  have hT : 1≤Real.sqrt (1+x) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hU : Real.sqrt (1+x)≤1+x := by
    have hAux : 1+x≤(1+x)^2 := by nlinarith only [hx.le,sq_nonneg x]
    exact Real.sqrt_le_iff.mpr ⟨by linarith,hAux⟩
  have hDev : |c/q-θ/q|≤2*r*p := by
    rw [←sub_div,abs_div,abs_of_pos hq]
    refine (div_le_div_of_nonneg_right h hq.le).trans ?_
    rw [mul_div_assoc,hScale]
    have hW : Real.sqrt (1+x)≤2 := hU.trans (by linarith)
    have hpW := mul_le_mul_of_nonneg_left hW (mul_nonneg hr hp.le)
    nlinarith only [hpW]
  have hOff : |θ/q-p|≤x*p := by
    rw [hScale,abs_of_nonneg (by
      have hM := mul_le_mul_of_nonneg_left hT hp.le
      linarith only [hM])]
    have hM := mul_le_mul_of_nonneg_left hU hp.le
    nlinarith only [hM]
  have hC : 0≤c := by
    have hL := (abs_le.mp h).1
    have hR := mul_le_mul_of_nonneg_right hr1 hθ.le
    linarith only [hL,hR]
  refine ⟨div_nonneg hC hq.le,?_⟩
  change |c/q-p|≤(2*r+x)*p
  rw [show c/q-p=(c/q-θ/q)+(θ/q-p) by ring]
  exact (abs_add _ _).trans ((add_le_add hDev hOff).trans_eq (by ring))

end
end JSP960.TrueFourCycle
