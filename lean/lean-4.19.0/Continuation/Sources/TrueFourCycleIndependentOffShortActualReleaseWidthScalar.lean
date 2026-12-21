module

public import TrueFourCycleIndependentOffShortActualReleaseCutoffScalar
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle
open JSP960.TerminalDegreeAdaptive
open scoped BigOperators Topology
noncomputable section

/-- Any fixed width in the local port powers is swallowed at the
same exponent κ/20. The proof uses the uniform S≤log N from the
actual integer cut, never an arbitrary time distribution. -/
theorem off_short_release_port_width_scalar (L : ℕ) :
    ∃ Cw : ℝ,0≤Cw ∧ ∀ᶠ N : ℕ in atTop,∀ h : ℝ,1≤h→h≤N→
      offShortReleasePortWidth N L h/((N:ℝ)*h)≤ Cw*(N:ℝ)^(offDeepEta/20) := by
  let Cw : ℝ := ∑ m∈range (2*L+1),∑ a∈(range (L+1)).filter (fun a=>a≤ m ∧ m-a≤L),
    (m.choose a:ℝ)*offShortReleaseLocalWidth a (m-a)
  let v : ℝ := (offDeepEta/20)/((2*L+1:ℕ):ℝ)
  have hv : 0<v := by unfold v; exact div_pos (by norm_num [offDeepEta]) (by positivity)
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hvLog := hCast.eventually ((isLittleO_log_rpow_atTop hv).bound
      (show (0:ℝ)<1 by norm_num))
  refine ⟨Cw,by unfold Cw offShortReleaseLocalWidth; positivity,?_⟩
  filter_upwards [hvLog,eventually_ge_atTop (12:ℕ)] with N hLog hn
  intro h hh hhN
  have hN12 : (12:ℝ)≤N := by exact_mod_cast hn
  have hN1 : (1:ℝ)≤N := by linarith
  have hN0 : (0:ℝ)<N := by linarith
  let S := degreeGateNormHorizon h
  have hS : 0≤S := (degree_gate_normal_horizon_pos h (by linarith)).le
  have hL : Real.log (N:ℝ)≤(N:ℝ)^v := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hN1),
      abs_of_nonneg (Real.rpow_nonneg hN0.le _),one_mul] using hLog
  have hSup : S≤(N:ℝ)^v := (normalizedFinalTime_le_log (by linarith : (3:ℝ)≤N) (by linarith) hhN).trans hL
  have hP (m : ℕ) (hm : m∈range (2*L+1)) : S^(m+1)≤(N:ℝ)^(offDeepEta/20) := by
    refine (pow_le_pow_left₀ hS hSup _).trans ?_
    rw [←Real.rpow_natCast,←Real.rpow_mul hN0.le]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hm' : ((m+1:ℕ):ℝ)≤((2*L+1:ℕ):ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hm)
    calc
      _ ≤ v*((2*L+1:ℕ):ℝ) := mul_le_mul_of_nonneg_left hm' hv.le
      _ = _ := by unfold v; exact div_mul_cancel₀ _ (by positivity)
  unfold offShortReleasePortWidth
  rw [Finset.sum_div]
  unfold Cw
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  rw [Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  have hc : 0≤(m.choose a:ℝ)*offShortReleaseLocalWidth a (m-a) := by
    unfold offShortReleaseLocalWidth
    positivity
  calc
    _ = ((m.choose a:ℝ)*offShortReleaseLocalWidth a (m-a))*S^(m+1) := by
      field_simp [hN0.ne',show h≠0 by linarith]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hP m hm) hc

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
