module

public import TrueFourCycleEffectiveSignedResourceProxyCutoffNumbers
public import TrueFourCycleEffectiveSignedResourceProxyPhaseChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter JSP960.BookPrivateCavity
noncomputable section

set_option maxHeartbeats 3300000 in
theorem effective_proxy_l1_cutoff_small {D X p δ : ℝ}
    (hD : 0<D) (hX : 1≤X) (hp : 0≤p) (hpX : p≤X) (hδ : 0≤δ)
    (hDlarge : X^5/D≤1/10^12) (hδsmall : X^2*δ≤1/1000) :
    let r := 78*p/Real.sqrt D
    0≤r ∧ r≤1 ∧ (384/D)≤1/2 ∧ X*(36*r+4*δ)+2*X*24*(384/D)≤1/2 := by
  intro r
  have hX₀ : 0≤X := zero_le_one.trans hX
  have hSQ := Real.sqrt_pos.mpr hD
  have hr : 0≤r := by unfold r; positivity
  have H := (div_le_iff₀ hD).mp hDlarge
  have hDlarge' : 10^12*X^5≤D := by norm_num at H ⊢; linarith
  have hXP : 1≤X^5 := one_le_pow₀ hX
  have hDmin : (10:ℝ)^12≤D := by norm_num at hDlarge' ⊢; nlinarith only [hDlarge',hXP]
  have hS : (10:ℝ)^6*X^2≤Real.sqrt D := by
    apply le_of_not_gt
    intro h
    have hh := mul_self_lt_mul_self hSQ.le h
    have hXP' : X^4≤X^5 := pow_le_pow_right₀ hX (by norm_num)
    have q : ((10:ℝ)^6*X^2)*((10:ℝ)^6*X^2)=(10:ℝ)^12*X^4 := by ring
    rw [←sq,Real.sq_sqrt hD.le,q] at hh
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hXP' (by positivity : 0≤(10:ℝ)^12)).trans hDlarge')) hh
  have hXR : X*r≤78/10^6 := by
    unfold r
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hSQ).mpr
    have H := mul_le_mul_of_nonneg_left hS (show 0≤(78:ℝ)/10^6 by positivity)
    have H' := mul_le_mul_of_nonneg_left hpX (show 0≤78*X by positivity)
    nlinarith only [H,H']
  have hr1 : r≤1 := by
    have H := mul_le_mul_of_nonneg_right hX hr
    norm_num at hXR
    linarith
  have hδX : X*δ≤1/1000 :=
    (mul_le_mul_of_nonneg_right (show X≤X^2 by nlinarith only [mul_nonneg hX₀ (show 0≤X-1 by linarith)]) hδ).trans hδsmall
  have hXD : X/D≤1/10^12 := by
    exact (div_le_div_of_nonneg_right (by simpa using pow_le_pow_right₀ hX (show (1:ℕ)≤5 by norm_num)) hD.le).trans hDlarge
  have H₄ : (384/D)≤1/2 := (div_le_iff₀ hD).mpr (by norm_num at hDmin; linarith)
  refine ⟨hr,hr1,H₄,?_⟩
  rw [show X*(36*r+4*δ)+2*X*24*(384/D)=36*(X*r)+4*(X*δ)+18432*(X/D) by ring]
  norm_num at hXR hδX hXD ⊢
  linarith only [hXR,hδX,hXD]

#print axioms effective_proxy_l1_cutoff_small
end
end JSP960.TrueFourCycle
