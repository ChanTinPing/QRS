module

public import TrueFourCycleEffectivePhysicalStarGeometry
public import TrueFourCycleEffectiveDuhamelLogBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

theorem effective_anchor_horizon_log {N D : ℝ} (hN : 3≤N) (hD : 0<D) (hU : D≤N) :
    degreeGateNormHorizon D ≤ Real.log N := by
  unfold degreeGateNormHorizon
  have hM : 1+2*D≤N^2 := by nlinarith only [hN,hU,mul_nonneg (show 0≤N-3 by linarith) (show 0≤N+1 by linarith)]
  have hh : Real.log (1+2*D)≤Real.log (N^2) := Real.log_le_log (by linarith) hM
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith

/-- Uniformly pay the local wheel discrepancy plus both actual
field perturbations by a genuine fixed spectral power. -/
theorem effective_anchor_actual_scalar_budget {a v : ℝ}
    (ha : 0<a) (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    let w := bflSignedWeight canonicalBFLM 1 0
    let b := a/(8*((2^(37:ℕ):ℕ):ℝ))
    let η := min b (canonicalBFLGamma-3*v)/2
    0<η ∧ ∀ᶠ N : ℕ in atTop,∀ ε : ℝ,
      0≤ε → ε ≤ 1000*w*(N:ℝ)^(-(canonicalBFLGamma-3*v)) →
      ε≤1 ∧ (N:ℝ)^(-a)+(N:ℝ)^(-b)+6*ε ≤ (N:ℝ)^(-η) := by
  dsimp only
  let w := bflSignedWeight canonicalBFLM 1 0
  let b := a/(8*((2^(37:ℕ):ℕ):ℝ))
  let η := min b (canonicalBFLGamma-3*v)/2
  have hg : 0<canonicalBFLGamma := by norm_num [canonicalBFLGamma,canonicalBFLM]
  have hb : 0<b := by unfold b; positivity
  have hw : 0≤w := by unfold w bflSignedWeight; positivity
  have hη : 0<η := half_pos (lt_min hb (by linarith))
  refine ⟨hη,?_⟩
  have hR := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop hη).eventually_ge_atTop (2+6000*w))
  filter_upwards [hR,eventually_ge_atTop (1:ℕ)] with N hR hN ε hε hEp
  change 2+6000*w≤(N:ℝ)^η at hR
  have hN' : (1:ℝ)≤N := by exact_mod_cast hN
  have hPos : (0:ℝ)<N := zero_lt_one.trans_le hN'
  have h2η : 2*η=min b (canonicalBFLGamma-3*v) := by dsimp [η]; ring
  have h2A : 2*η≤a := by
    rw [h2η]
    exact (min_le_left _ _).trans (by unfold b; exact div_le_self ha.le (by norm_num))
  have h2B : 2*η≤b := by rw [h2η]; exact min_le_left _ _
  have h2G : 2*η≤canonicalBFLGamma-3*v := by rw [h2η]; exact min_le_right _ _
  have hR₁ := Real.rpow_le_rpow_of_exponent_le hN' (show -a≤-(2*η) by linarith)
  have hR₂ := Real.rpow_le_rpow_of_exponent_le hN' (show -b≤-(2*η) by linarith)
  have hR₃ := Real.rpow_le_rpow_of_exponent_le hN'
    (show -(canonicalBFLGamma-3*v)≤-(2*η) by linarith)
  have hE : ε≤(1000*w)*(N:ℝ)^(-(2*η)) :=
    hEp.trans (mul_le_mul_of_nonneg_left hR₃ (by positivity))
  have hGain : (2+6000*w)*(N:ℝ)^(-(2*η)) ≤ (N:ℝ)^(-η) := by
    refine (mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hPos.le _)).trans_eq ?_
    rw [←Real.rpow_add hPos]
    congr 1
    ring
  have hTotal : (N:ℝ)^(-a)+(N:ℝ)^(-b)+6*ε≤(N:ℝ)^(-η) := by
    refine (show _≤(2+6000*w)*(N:ℝ)^(-(2*η)) from ?_).trans hGain
    linarith only [hR₁,hR₂,hE]
  refine ⟨?_,hTotal⟩
  have hOne : (N:ℝ)^(-η)≤1 := by
    rw [←Real.rpow_zero (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith)
  have hN1 := Real.rpow_nonneg hPos.le (-a)
  have hN2 := Real.rpow_nonneg hPos.le (-b)
  linarith only [hTotal,hOne,hN1,hN2]

#print axioms effective_anchor_actual_scalar_budget
end
end JSP960.TrueFourCycle
