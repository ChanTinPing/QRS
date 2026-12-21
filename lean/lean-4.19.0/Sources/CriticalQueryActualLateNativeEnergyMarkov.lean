module

public import CriticalQueryActualLateNativeCashClosure
@[expose] public section

/-! Population-energy terms of the actual count-driven FIFO tail.
The three signed/unsigned host scores share the same deterministic degree energy. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable
open scoped Topology
noncomputable section

set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 1100000 in
theorem native_closed_fifo_energy_markov
    (R D U VP VC K C a η : ℝ) (m : ℕ)
    (hR : 2≤R) (hD : R/2≤D) (hU0 : 0≤U) (hU : U≤R^(3+η/4))
    (hVP : VP≤16*(U/D^2)) (hVC : VC≤876*(U/D^2)+12)
    (hK0 : 0≤K) (hK : K≤R^a) (hC0 : 0≤C) (hC : C+1≤R^(η/4))
    (hη : 0≤η) (hm : oneOrdinalScoreFactor m≤R^(η/4)) :
    let F := R^(a+1+η)
    let L := R^(a-1+η)
    let H := K*(C+1)*oneOrdinalScoreFactor m
    H*((U/R^2)/F+(VP/R^2)/L+(VC/R^2)/L)≤3581*R^(-η/4) := by
  dsimp only
  let F := R^(a+1+η)
  let L := R^(a-1+η)
  let H := K*(C+1)*oneOrdinalScoreFactor m
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  have hQ : 0<R^2 := sq_pos_of_pos hR0
  have hP (x : ℝ) : 0<R^x := Real.rpow_pos_of_pos hR0 _
  have hD0 : 0<D := (half_pos hR0).trans_le hD
  have hD2 : R^2/4≤D^2 := by
    have h := (sq_le_sq₀ (half_pos hR0).le hD0.le).mpr hD
    nlinarith only [h]
  have hDn : U/D^2≤4*R^(1+η/4) := by
    refine (div_le_div_of_nonneg_left hU0 (by positivity) hD2).trans ?_
    have h := div_le_div_of_nonneg_right hU (show 0≤R^2/4 by positivity)
    apply h.trans_eq
    rw [show 1+η/4=(3+η/4)-2 by ring,Real.rpow_sub hR0,Real.rpow_two]
    ring
  have hDeg : U/R^2≤R^(1+η/4) := by
    apply (div_le_div_of_nonneg_right hU hQ.le).trans_eq
    rw [show 1+η/4=(3+η/4)-2 by ring,Real.rpow_sub hR0,Real.rpow_two]
  have hPhi : VP/R^2≤64*R^(-1+η/4) := by
    have hV : VP≤64*R^(1+η/4) := hVP.trans
      ((mul_le_mul_of_nonneg_left hDn (by norm_num : (0:ℝ)≤16)).trans_eq (by ring))
    have h := div_le_div_of_nonneg_right hV hQ.le
    apply h.trans_eq
    rw [show -1+η/4=(1+η/4)-2 by ring,Real.rpow_sub hR0,Real.rpow_two]
    ring
  have hCoeff : VC/R^2≤3516*R^(-1+η/4) := by
    have h := div_le_div_of_nonneg_right (hVC.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hDn (by norm_num : (0:ℝ)≤876)) 12)) hQ.le
    have hC' : 12/R^2≤12*R^(-1+η/4) := by
      rw [show 12/R^2=12*R^(-2:ℝ) by rw [Real.rpow_neg hR0.le,Real.rpow_two]; ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)) (by norm_num)
    have hh : (876*(4*R^(1+η/4))+12)/R^2=3504*R^(-1+η/4)+12/R^2 := by
      rw [show -1+η/4=(1+η/4)-2 by ring,Real.rpow_sub hR0,Real.rpow_two]
      ring
    rw [hh] at h
    linarith only [h,hC']
  have hH0 : 0≤H := by unfold H oneOrdinalScoreFactor; positivity
  have hH : H≤R^(a+η/2) := by
    have h0' : 0≤oneOrdinalScoreFactor m := by unfold oneOrdinalScoreFactor; positivity
    have h := latePhysicalPowerMul R K (C+1) a (η/4) hR0 hK0 (by positivity) hK hC
    have hx := latePhysicalPowerMul R (K*(C+1)) _ (a+η/4) (η/4) hR0 (by positivity) h0' h hm
    exact hx.trans_eq (by congr 1; ring)
  have hL0 : 0<L := hP _
  have hF0 : 0<F := hP _
  have hFpow : R^(1+η/4)/F=R^(-a-3*η/4) := by
    unfold F
    rw [←Real.rpow_sub hR0]
    congr 1; ring
  have hLpow : R^(-1+η/4)/L=R^(-a-3*η/4) := by
    unfold L
    rw [←Real.rpow_sub hR0]
    congr 1; ring
  have hsum : (U/R^2)/F+(VP/R^2)/L+(VC/R^2)/L≤3581*R^(-a-3*η/4) := by
    have h1 := div_le_div_of_nonneg_right hDeg hF0.le
    have h2 := div_le_div_of_nonneg_right hPhi hL0.le
    have h3 := div_le_div_of_nonneg_right hCoeff hL0.le
    rw [hFpow] at h1
    rw [mul_div_assoc,hLpow] at h2 h3
    linarith only [h1,h2,h3]
  change H*((U/R^2)/F+(VP/R^2)/L+(VC/R^2)/L)≤_
  refine (mul_le_mul_of_nonneg_left hsum hH0).trans ?_
  have h := mul_le_mul_of_nonneg_right hH (by positivity : 0≤3581*R^(-a-3*η/4))
  apply h.trans_eq
  calc
    _ = 3581*(R^(a+η/2)*R^(-a-3*η/4)) := by ring
    _ = _ := by rw [←Real.rpow_add hR0,show a+η/2+(-a-3*η/4)= -η/4 by ring]

#print axioms native_closed_fifo_energy_markov
end
end JSP960.CriticalQuery.FixedSample
