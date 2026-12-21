module

public import CriticalQueryActualLateNativeSignedInputs
public import CriticalQueryActualLateMarkerCashOut
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
set_option linter.unnecessarySeqFocus false
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem literal_host_relative_variance_eq_energy (G : SimpleGraph V) [DecidableRel G.Adj]
    (hD : 0<FixedRawHostWindow.mean G) :
    let D := FixedRawHostWindow.mean G
    terminalRelativeDegreeVariance G =
      (euclid (fun x=>degreeReal G x-D))^2/((Fintype.card V:ℝ)*D^2) := by
  dsimp only
  let D := FixedRawHostWindow.mean G
  unfold terminalRelativeDegreeVariance forestUniformMean
  rw [card_univ]
  change (∑ x,(1-degreeReal G x/D)^2)/(Fintype.card V:ℝ)=_
  have he (x : V) : (1-degreeReal G x/D)^2=(degreeReal G x-D)^2/D^2 := by field_simp [hD.ne']; ring
  simp only [he,←sum_div,euclid,Real.sq_sqrt (by positivity : 0≤∑ x,(degreeReal G x-D)^2)]
  rw [div_div,mul_comm]
  change _=Real.sqrt (∑ x,(degreeReal G x-D)^2)^2/_
  rw [Real.sq_sqrt (by positivity)]

omit [DecidableEq V] in
theorem literal_host_abs_degree_mean_upper [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R E : ℝ) (hR : 1≤R) (hE : 0≤E)
    (hN : (Fintype.card V:ℝ)=R^2)
    (hEnergy : (euclid (fun x=>degreeReal G x-FixedRawHostWindow.mean G))^2≤E^2*R^3) :
    (∑ x,|degreeReal G x-FixedRawHostWindow.mean G|)/(Fintype.card V:ℝ)≤E*√R := by
  let D := FixedRawHostWindow.mean G
  let f := fun x=>degreeReal G x-D
  let g := fun x=>|f x|
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hC := native_mean_bound_norm g
  have hg : 0≤hostMean g := by unfold hostMean g; positivity
  rw [abs_of_nonneg hg,hN,Real.sqrt_sq hR0.le] at hC
  have he : euclid g=euclid f := by unfold euclid g; simp only [sq_abs]
  rw [he] at hC
  have hA : euclid f≤E*R*√R := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hR0.le]
    convert hEnergy using 1 <;> ring
  exact hC.trans ((div_le_div_of_nonneg_right hA hR0.le).trans_eq (by field_simp [hR0.ne']; ring))

set_option maxHeartbeats 1100000 in
theorem literal_mark_rate_bill_native_scale
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (R E ε : ℝ) (s : ℕ)
    (hR : 2≤R) (hE : 1≤E) (hε0 : 0≤ε) (hε : ε≤1/√R)
    (hN : (Fintype.card V:ℝ)=R^2)
    (hDL : R/2≤FixedRawHostWindow.mean G) (hDU : FixedRawHostWindow.mean G≤R)
    (hV : terminalRelativeDegreeVariance G≤E^2/R) :
    FixedRawHostWindow.rateBill G Wh s ε ≤
      16*(Wh.B:ℝ)*((Wh.B:ℝ)+1)*(s:ℝ)*(Wh.K:ℝ)/R^2+
        (27+12*E+E^2)*√R/R^2 := by
  let D := FixedRawHostWindow.mean G
  let N := (Fintype.card V:ℝ)
  let B : ℝ := Wh.B
  let K : ℝ := Wh.K
  let V := terminalRelativeDegreeVariance G
  let w := Real.sqrt R
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  have hD : 0<D := Wh.mean_pos
  have hw : 0<w := Real.sqrt_pos.mpr hR0
  have hw1 : 1≤w := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hR1
  have hw2 : w^2=R := Real.sq_sqrt hR0.le
  have hE0 : 0≤E := zero_le_one.trans hE
  have hB0 : 0≤B := Nat.cast_nonneg _
  have hV0 : 0≤V := by unfold V terminalRelativeDegreeVariance forestUniformMean; positivity
  have hNs : N=R^2 := hN
  have hN0 : 0<N := hNs ▸ (by positivity)
  have hND : 0<N-1 := by rw [hNs]; nlinarith only [hR,sq_nonneg (R-2)]
  have hNhalf : N/2≤N-1 := by rw [hNs]; nlinarith only [hR,sq_nonneg (R-2)]
  have hL2 : D^2≥R^2/4 := by
    have h := (sq_le_sq₀ (show 0≤R/2 by positivity) hD.le).mpr hDL
    linarith only [h]
  change ε≤1/w at hε
  have hε1 : ε≤1 := hε.trans ((div_le_one hw).mpr hw1)
  have hε2 : ε^2≤ε := by nlinarith only [mul_nonneg hε0 (sub_nonneg.mpr hε1)]
  have hVnorm : √V≤E/w := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hV0,div_pow,hw2]
    exact hV
  have hTone : 8*(2*ε+ε^2)+12*√V+V≤(24+12*E+E^2)/w := by
    have hVr : V≤E^2/w := by
      have hwr : w≤R := by
        apply (sq_le_sq₀ hw.le hR0.le).mp
        rw [hw2]
        nlinarith only [mul_le_mul_of_nonneg_right hR1 hR0.le]
      exact hV.trans (div_le_div_of_nonneg_left (sq_nonneg _) hw hwr)
    have hEe : 8*(2*ε+ε^2)≤24/w := by
      have ht := mul_le_mul_of_nonneg_left hε (show 0≤(24:ℝ) by norm_num)
      exact (show 8*(2*ε+ε^2)≤24*ε by linarith only [hε2]).trans (by simpa only [mul_one_div] using ht)
    have ht := mul_le_mul_of_nonneg_left hVnorm (show 0≤(12:ℝ) by norm_num)
    exact (add_le_add (add_le_add hEe ht) hVr).trans_eq (by ring)
  have hOne : (2*B/D)*((K*(B+1)/(D/2))*(s:ℝ))≤16*B*(B+1)*(s:ℝ)*K/R^2 := by
    have hDiv := div_le_div_of_nonneg_left (show (0:ℝ)≤4*B*(B+1)*(s:ℝ)*K by dsimp only [K]; positivity)
      (show (0:ℝ)<R^2/4 by positivity) hL2
    convert hDiv using 1 <;> field_simp [hD.ne',hR0.ne'] <;> ring
  have hTwo : (8*(2*ε+ε^2)+12*√V+V)*D/N≤(24+12*E+E^2)*w/R^2 := by
    have hDr : D/N≤1/R := by
      rw [hNs]
      have h := div_le_div_of_nonneg_right hDU (sq_nonneg R)
      exact h.trans_eq (by field_simp [hR0.ne']; ring)
    have h := mul_le_mul hTone hDr (div_nonneg hD.le hN0.le) (show 0≤(24+12*E+E^2)/w by positivity)
    rw [mul_div_assoc]
    refine h.trans_eq ?_
    have he : (1/w)*(1/R)=w/R^2 := by
      rw [←hw2]
      field_simp [hw.ne']; ring
    have hFactor : (24+12*E+E^2)/w*(1/R)=(24+12*E+E^2)*((1/w)*(1/R)) := by ring
    rw [hFactor,he]
    ring
  have hThree : 1/N+D/(N*(N-1))≤3*w/R^2 := by
    have hc : D/(N-1)≤2/R := by
      have h := div_le_div_of_nonneg_left hD.le (show 0<N/2 by positivity) hNhalf
      have hh := div_le_div_of_nonneg_right hDU (show 0≤N/2 by positivity)
      exact h.trans (hh.trans_eq (by rw [hNs]; field_simp [hR0.ne']; ring))
    have hc' : D/(N*(N-1))≤2/R^2 := by
      rw [mul_comm N (N-1),←div_div]
      have hh := div_le_div_of_nonneg_right (hc.trans ((div_le_one hR0).mpr hR)) hN0.le
      rw [hNs] at hh ⊢
      exact hh.trans (div_le_div_of_nonneg_right (show (1:ℝ)≤2 by norm_num) (sq_nonneg R))
    have hNr : 1/N=1/R^2 := by rw [hNs]
    rw [hNr]
    have hs := div_le_div_of_nonneg_right (show (3:ℝ)≤3*w by linarith) (sq_nonneg R)
    have hh := add_le_add_left hc' (1/R^2)
    exact hh.trans ((show 1/R^2+2/R^2=3/R^2 by ring).trans_le hs)
  unfold FixedRawHostWindow.rateBill
  push_cast
  have hc : (↑Wh.K:ℝ)*↑Wh.B+(↑Wh.K:ℝ)=K*(B+1) := by unfold K B; ring
  rw [hc]
  change (2*B/D)*((K*(B+1)/(D/2))*(s:ℝ))+
    (8*(2*ε+ε^2)+12*√V+V)*D/N+1/N+D/(N*(N-1))≤
    16*B*(B+1)*(s:ℝ)*K/R^2+(27+12*E+E^2)*w/R^2
  have hh := add_le_add (add_le_add hOne hTwo) hThree
  convert hh using 1 <;> ring

#print axioms literal_mark_rate_bill_native_scale
end
end JSP960.CriticalQuery.FixedSample
