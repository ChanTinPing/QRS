module

public import TrueFourCycleIndependentOffShortTruePivotClock
public import TrueFourCycleIndependentOffFixedTotalClock
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- The one literal paired fork weight times its k earlier trunk
normalizers is bounded by the local port factor times the k-clock
factorial. The fork itself is not a second independent tip. -/
theorem off_short_one_port_fork_majorant
    (h : ℝ) (hh : 0<h) (a b k : ℕ) :
    let S := degreeGateNormHorizon h
    h^k*degreeGateForkMass h a b (k+1) 1 ≤
      (((a+b).choose a:ℝ)*h⁻¹^(1+a+b)*S^(1+a+b))*
        (S^k/(k.factorial:ℝ)) := by
  intro S
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh).le
  have hExact := off_native_fixed_total_clock_exact h hh a b (k+1)
  have hOne : h⁻¹^(1+a+b)*h^(1+a+b)=1 := by
    rw [←mul_pow,inv_mul_cancel₀ hh.ne',one_pow]
  have hH : h^(k+1+a+b)=h^k*h^(1+a+b) := by
    rw [←pow_add]
    congr 1
    omega
  have hS' : S^(k+1+a+b)=S^(1+a+b)*S^k := by
    rw [←pow_add]
    congr 1
    omega
  calc
    _ = h⁻¹^(1+a+b)*(h^(k+1+a+b)*degreeGateForkMass h a b (k+1) 1) := by
      rw [hH]
      calc
        _ = h^k*1*degreeGateForkMass h a b (k+1) 1 := by ring
        _ = _ := by rw [←hOne]; ring
    _ = (((a+b).choose a:ℝ)*h⁻¹^(1+a+b)*S^(1+a+b))*
        (S^k/((k+1+a+b).factorial:ℝ)) := by
      rw [hExact]
      change h⁻¹^(1+a+b)*(_*S^(k+1+a+b)/_) = _
      rw [hS']
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le (show k≤k+1+a+b by omega)

/-- Substitute the actual fork weight rather than a parameterized
trunk weight in the fixed-pivot bound. This is the unsigned leading
relative-calibration mass after summing original roots once. -/
theorem off_short_true_port_signed_mass_cap_unsigned
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ)
    (h ζ : ℝ) (a b J : ℕ) (f : CutEdge G)
    (hh : 1≤h) (hζ : 0≤ζ)
    (hSmall : ζ*degreeGateNormHorizon h≤1)
    (hClock : 2*degreeGateNormHorizon h=Real.log (1+2*h))
    (hRow : ∀ e : CutEdge G, h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
      if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
      then (1:ℝ) else 0) ≤ 2*(1+ζ))
    (hPow : ∀ k : ℕ,∀ e : CutEdge G,
      0≤((offShortTrueIncidenceMatrix G T hw h)^k) e f) :
    let S := degreeGateNormHorizon h
    (∑ k∈range J, (h^k*degreeGateForkMass h a b (k+1) 1)*
      (∑ e : CutEdge G,((offShortTrueIncidenceMatrix G T hw h)^k) e f))≤
    (((a+b).choose a:ℝ)*h⁻¹^(1+a+b)*S^(1+a+b))*((3*Real.exp 2)*h) := by
  intro S
  have hh' : 0<h := by linarith
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh').le
  let C : ℝ := ((a+b).choose a:ℝ)*h⁻¹^(1+a+b)*S^(1+a+b)
  let B := offShortTrueIncidenceMatrix G T hw h
  calc
    _ ≤ ∑ k∈range J,C*((S^k/(k.factorial:ℝ))*(∑ e : CutEdge G,(B^k) e f)) := by
      apply Finset.sum_le_sum
      intro k _
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (off_short_one_port_fork_majorant h hh' a b k)
        (Finset.sum_nonneg fun e _=>hPow k e)
    _ = C*(∑ k∈range J,(S^k/(k.factorial:ℝ))*(∑ e : CutEdge G,(B^k) e f)) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (off_short_compatible_true_pivot_clock G T hw h S ζ J f
      hh hS hζ hSmall hClock hRow) (by positivity)

end
end JSP960.TrueFourCycle
