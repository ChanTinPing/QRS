module

public import TrueFourCycleEffectiveSignedResourceProxyPathOmitRebaseScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open Set JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

/-- A repeat/chord/trim error paid against an absolute e^(2u) roster
fits the signed e^u budget once its coefficient is small after one
factor of sqrt(D). No cancellation of rejected actual paths is used. -/
theorem effective_proxy_topology_error_absorbed
    {D u K δ p ε b : ℝ}
    (hD : 1≤D) (hu : u∈Icc 0 (degreeGateNormHorizon D))
    (hK : 0≤K) (hδ : 0≤δ) (hp : 0≤p) (hε : 0≤ε)
    (hSmall : 2*((δ/D+p+ε)*Real.sqrt D)≤b) :
    K*(δ/D+p+ε)*Real.exp (2*u)≤(K*b)*Real.exp u := by
  have hD' : 0<D := zero_lt_one.trans_le hD
  have hEx : Real.exp u≤2*Real.sqrt D := by
    have H := Real.exp_le_exp.mpr (show 2*u≤2*degreeGateNormHorizon D by linarith [hu.2])
    rw [effective_proxy_phase_left_exp hD',show Real.exp (2*u)=(Real.exp u)^2 by
      rw [sq,←Real.exp_add];congr 1;ring] at H
    by_contra! hh
    have hh' := mul_self_lt_mul_self (by positivity : 0≤2*Real.sqrt D) hh
    nlinarith only [hh',H,Real.sq_sqrt hD'.le,hD]
  have hb : (δ/D+p+ε)*Real.exp u≤b := by
    calc
      _ ≤ (δ/D+p+ε)*(2*Real.sqrt D) := mul_le_mul_of_nonneg_left hEx (by positivity)
      _ = 2*((δ/D+p+ε)*Real.sqrt D) := by ring
      _ ≤ _ := hSmall
  rw [show 2*u=u+u by ring,Real.exp_add]
  have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (Real.exp_nonneg u)) hK
  simpa only [mul_assoc] using H

#print axioms effective_proxy_topology_error_absorbed
end
end JSP960.TrueFourCycle
