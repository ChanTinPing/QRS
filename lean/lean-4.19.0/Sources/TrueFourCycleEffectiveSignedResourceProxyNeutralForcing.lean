module

public import TrueFourCycleEffectiveSignedResourceProxyPhaseChart
public import TrueFourCycleEffectiveSignedResourceProxySourceUnits
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset JSP960.BookPrivateCavity
open scoped BigOperators
noncomputable section

/-- Moving from the calibrated private passive multiplier to the
manufactured proxy passive multiplier costs one controlled sup
error, with absolute neutral roster measured before summing roots. -/
theorem effective_proxy_signed_neutral_forcing {E T : Type*} [Fintype E]
    (row : E→Finset T) (Ψ C L M : E→T→ℝ) (m : E→ℝ)
    {D u p B K : ℝ} (hD : 1≤D) (hp : 0≤p) (hK : 0≤K)
    (hu : u∈Icc 0 (degreeGateNormHorizon D))
    (hm : ∀ e,0 < m e) (hM : ∀ e q,q∈row e→0<M e q)
    (hδ : ∀ e q,q∈row e→|L e q/M e q-1|≤(13*p/D^2)*Real.exp (3*u))
    (hMain : (∑ e,|∑ q∈row e,(Real.exp (2*u)/D)*((Ψ e q+M e q*C e q)/m e)|)≤B*Real.exp u)
    (hNeutral : (∑ e,∑ q∈row e,|(Real.exp (2*u)/D)*((M e q*C e q)/m e)|)≤K*Real.exp (2*u)) :
    (∑ e,|∑ q∈row e,(Real.exp (2*u)/D)*((Ψ e q+L e q*C e q)/m e)|)≤
      (B+156*p*K)*Real.exp u := by
  have hd : 0<D := zero_lt_one.trans_le hD
  have hSQ := Real.sqrt_pos.mpr hd
  let ε := 78*p/Real.sqrt D
  have hε : 0≤ε := by unfold ε; positivity
  have h3 := (Real.exp_le_exp.mpr (show 3*u≤3*degreeGateNormHorizon D by linarith only [hu.2])).trans
    (effective_proxy_phase_cubic_cap hD)
  have hErr (e : E) (q : T) (hq : q∈row e) :
      |L e q/M e q-1|≤ε := by
    refine (hδ e q hq).trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_)
    unfold ε
    field_simp [hd.ne',hSQ.ne']
    calc
      _ = 78*p*D*(Real.sqrt D)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hd.le]; ring
  have hEx : Real.exp u≤2*Real.sqrt D := by
    have h2 := (Real.exp_le_exp.mpr (show 2*u≤2*degreeGateNormHorizon D by linarith only [hu.2]))
    rw [effective_proxy_phase_left_exp hd,show Real.exp (2*u)=(Real.exp u)^2 by rw [sq,←Real.exp_add]; congr 1; ring] at h2
    by_contra! H
    have H' := mul_self_lt_mul_self (by positivity : 0≤2*Real.sqrt D) H
    nlinarith only [h2,H',Real.sq_sqrt hd.le,hD]
  let F := fun e q=>(Real.exp (2*u)/D)*((Ψ e q+M e q*C e q)/m e)
  let G := fun e q=>(Real.exp (2*u)/D)*((M e q*C e q)/m e)
  have hDecomp (e : E) (q : T) (hq : q∈row e) :
      (Real.exp (2*u)/D)*((Ψ e q+L e q*C e q)/m e) =
        F e q+(L e q/M e q-1)*G e q := by
    unfold F G
    have H := hM e q hq
    field_simp [H.ne',(hm e).ne',hd.ne']
    ring
  have hRow (e : E) :
      |∑ q∈row e,(Real.exp (2*u)/D)*((Ψ e q+L e q*C e q)/m e)|≤
        |∑ q∈row e,F e q|+ε*(∑ q∈row e,|G e q|) := by
    rw [sum_congr rfl (hDecomp e),sum_add_distrib]
    refine (abs_add_le _ _).trans (add_le_add_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) _)
    rw [mul_sum]
    exact sum_le_sum (fun q hq=>by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hErr e q hq) (abs_nonneg _))
  refine (sum_le_sum (fun e _=>hRow e)).trans ?_
  rw [sum_add_distrib,←mul_sum]
  have H := add_le_add hMain (mul_le_mul_of_nonneg_left hNeutral hε)
  refine H.trans ?_
  rw [show Real.exp (2*u)=Real.exp u*Real.exp u by rw [←Real.exp_add]; congr 1; ring]
  have hE : ε*K*Real.exp u≤156*p*K := by
    have H' := mul_le_mul_of_nonneg_left hEx (mul_nonneg hε hK)
    refine H'.trans_eq ?_
    unfold ε
    field_simp [hSQ.ne']
    ring
  have H' := mul_le_mul_of_nonneg_right hE (Real.exp_nonneg u)
  nlinarith only [H',show ε*(K*(Real.exp u*Real.exp u))=(ε*K*Real.exp u)*Real.exp u by ring]

#print axioms effective_proxy_signed_neutral_forcing
end
end JSP960.TrueFourCycle
