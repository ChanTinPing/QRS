module

public import TrueFourCycleEffectiveSignedResourceProxyPhaseChart
public import TrueFourCycleEffectiveSignedResourceProxyPhaseBootstrap
@[expose] public section

namespace JSP960.TrueFourCycle
open Set JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

/-- Every power loss in the local bootstrap remains explicit. It
requires only P/(sqrt D) smaller than a fixed multiple of the box
width. The whole-roster signed source is not used here. -/
theorem effective_proxy_bootstrap_numbers {D P ρ : ℝ}
    (hD : 768≤D) (hP : 0≤P)
    (hSmall : 144*P≤Real.sqrt D*ρ) :
    let S := degreeGateNormHorizon D
    let A := 6*P/D^3
    let B := 2*P/D^2
    let e := 48/D
    let f := 12/D
    let K := B+8*A
    e≤1 ∧ 4*e≤1/4 ∧ 4*f≤e ∧
      4*K*Real.exp (3*S)≤ρ/2 ∧
      (f/3)*(4*K+(2*A+(8*e/3)*K))*Real.exp (3*S)≤ρ/2 ∧
      (2*A+(8*e/3)*K)≤400*P/D^3 ∧ 4*K≤12*P/D^2 := by
  intro S A B e f K
  have hD₀ : 0<D := by linarith
  have hS := effective_proxy_phase_cubic_cap (show 1≤D by linarith)
  change Real.exp (3*S)≤6*D*Real.sqrt D at hS
  have he : e≤1 := (div_le_iff₀ hD₀).mpr (by linarith)
  have he' : 4*e≤1/4 := by unfold e; rw [←mul_div_assoc]; exact (div_le_iff₀ hD₀).mpr (by linarith)
  have hef : 4*f≤e := by unfold f e; rw [←mul_div_assoc]; norm_num
  have hK : K≤3*P/D^2 := by
    unfold K B A
    apply (sub_nonneg).mp
    have H : 3*P/D^2-(2*P/D^2+8*(6*P/D^3))=P*(D-48)/D^3 := by
      field_simp [hD₀.ne']; ring
    rw [H]
    exact div_nonneg (mul_nonneg hP (by linarith)) (by positivity)
  have hY : (2*A+(8*e/3)*K)≤400*P/D^3 := by
    have H := mul_le_mul_of_nonneg_left hK (show 0≤8*e/3 by unfold e; positivity)
    refine (add_le_add_left H _).trans ?_
    unfold A e
    have H' : 2*(6*P/D^3)+(8*(48/D)/3)*(3*P/D^2)=396*P/D^3 := by
      field_simp [hD₀.ne']; ring
    rw [H']
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hX : 4*K≤12*P/D^2 := (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)
  have hG : (f/3)*(4*K+(2*A+(8*e/3)*K))≤12*P/D^2 := by
    have H := mul_le_mul_of_nonneg_left (add_le_add hX hY) (show 0≤f/3 by unfold f; positivity)
    refine H.trans ?_
    have hPbig : 400*P/D^3≤P/D^2 := by
      apply (sub_nonneg).mp
      rw [show P/D^2-400*P/D^3=P*(D-400)/D^3 by field_simp [hD₀.ne']; ring]
      exact div_nonneg (mul_nonneg hP (by linarith)) (by positivity)
    refine (mul_le_mul_of_nonneg_left (add_le_add_left hPbig _) (show 0≤f/3 by unfold f; positivity)).trans ?_
    have hf : f/3≤1/2 := by unfold f; rw [div_div]; exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right hf (by positivity : 0≤12*P/D^2+P/D^2)).trans (by rw [show (1/2:ℝ)*(12*P/D^2+P/D^2)=(13/2)*P/D^2 by ring]; exact div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hCore : 12*P/D^2*Real.exp (3*S)≤ρ/2 := by
    refine (mul_le_mul_of_nonneg_left hS (by positivity : 0≤12*P/D^2)).trans ?_
    have hSQ : 0<Real.sqrt D := Real.sqrt_pos.mpr hD₀
    have H : 12*P/D^2*(6*D*Real.sqrt D)=72*P/Real.sqrt D := by
      field_simp [hD₀.ne',hSQ.ne']
      calc
        _ = 72*P*D*(Real.sqrt D)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hD₀.le]; ring
    rw [H]
    exact (div_le_iff₀ hSQ).mpr (by nlinarith only [hSmall])
  exact ⟨he,he',hef,(mul_le_mul_of_nonneg_right hX (Real.exp_nonneg _)).trans hCore,
    (mul_le_mul_of_nonneg_right hG (Real.exp_nonneg _)).trans hCore,hY,hX⟩

#print axioms effective_proxy_bootstrap_numbers
end
end JSP960.TrueFourCycle
