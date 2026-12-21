module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedNeutralRebase
public import TrueFourCycleEffectiveSignedResourceProxyTetraTimeBills
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory intervalIntegral JSP960.BookPrivateCavity
open scoped BigOperators Interval Classical
noncomputable section

theorem effective_proxy_safe_profile_square_int {D u : ℝ} (hD : 0<D) (hu : 0≤u) :
    (∫ t in (0:ℝ)..effectiveLinkPhysicalTime D u,(effectiveProxySafeProfile D t)^2)=u/D := by
  have H := intervalIntegral.integral_comp_mul_deriv
    (f:=effectiveLinkPhysicalTime D) (f':=fun v=>Real.exp (2*v)/D)
    (a:=0) (b:=u) (g:=fun t=>(effectiveProxySafeProfile D t)^2)
    (fun v _=>effective_link_physical_time_deriv D v hD)
    (by fun_prop) ((effective_proxy_safe_profile_cont hD).pow 2)
  have h0 : effectiveLinkPhysicalTime D 0=0 := by simp [effectiveLinkPhysicalTime]
  rw [h0] at H
  rw [←H]
  calc
    _ = ∫ _ in (0:ℝ)..u,1/D := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hu] at hv
      dsimp only [Function.comp_apply]
      rw [effective_proxy_safe_profile_phase hD hv.1]
      have hs := effective_proxy_phase_square v
      calc
        _ = (Real.exp (2*v)*(Real.exp (-v))^2)/D := by ring
        _ = _ := by rw [hs]
    _ = _ := by simp [div_eq_mul_inv]

/-- The literal one-parent omission is much closer to the common
private row than the separate calibrations to Q. The exact relation
survive=(1-hit)·omit is used, so the error can be paired with the
absolute neutral roster before summing. -/
theorem effective_proxy_private_omit_common_row_rate
    {E T : Type*} [DecidableEq T] (Γ : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) (hEq : Γ.pairedOnUnit hit)
    (hCont : ∀ e q,Continuous (hit e q))
    {D u : ℝ} (hD : 0<D) (hu : u∈Icc 0 (degreeGateNormHorizon D))
    (hSmall : 4*u/D≤1/2)
    (hBand : ∀ s∈Icc 0 (effectiveLinkPhysicalTime D u),∀ e q,
      0≤Γ.omit hit e q s ∧ Γ.omit hit e q s≤2*effectiveProxySafeProfile D s)
    (hSurvive : ∀ e,0<Γ.survive hit e (effectiveLinkPhysicalTime D u))
    (e : E) (q : T) (hq : q∈Γ.offers e) :
    let t := effectiveLinkPhysicalTime D u
    |Γ.omit hit e q t/Γ.survive hit e t-1|≤8*u/D := by
  intro t
  have ht := effective_proxy_phase_in_closed_unit hD hu
  let F := fun s=>Γ.omit hit (Γ.left e q) q s*Γ.omit hit (Γ.right e q) q s
  have hContO (f : E) : Continuous (Γ.omit hit f q) := by
    unfold Catalog.omit
    exact continuous_finset_prod _ fun b _=>continuous_const.sub (hCont f b)
  have hFc : Continuous F := (hContO _).mul (hContO _)
  have hF (s : ℝ) (hs : s∈Icc (0:ℝ) t) : F s≤4*(effectiveProxySafeProfile D s)^2 := by
    have L := hBand s hs (Γ.left e q) q
    have R := hBand s hs (Γ.right e q) q
    exact (mul_le_mul L.2 R.2 R.1 (L.1.trans L.2)).trans_eq (by ring)
  have hC4 : Continuous (fun s : ℝ=>4*(effectiveProxySafeProfile D s)^2) :=
    continuous_const.mul ((effective_proxy_safe_profile_cont hD).pow 2)
  have hUpper : (∫ s in (0:ℝ)..t,F s) ≤ ∫ s in (0:ℝ)..t,4*(effectiveProxySafeProfile D s)^2 :=
    intervalIntegral.integral_mono_on (μ:=volume) ht.1
      (hFc.intervalIntegrable _ _) (hC4.intervalIntegrable _ _) hF
  rw [intervalIntegral.integral_const_mul,effective_proxy_safe_profile_square_int hD hu.1] at hUpper
  have hj : hit e q t≤4*u/D :=
    (hEq e q t ht).trans_le (hUpper.trans_eq (by ring))
  have hj0 : 0≤hit e q t := by
    rw [hEq e q t ht]
    exact intervalIntegral.integral_nonneg ht.1 fun s hs=>
      mul_nonneg (hBand s hs _ q).1 (hBand s hs _ q).1
  have hDen : (1:ℝ)/2≤1-hit e q t := by linarith only [hj,hSmall]
  have hDp : 0<1-hit e q t := lt_of_lt_of_le (by norm_num) hDen
  have H := survive_eq_mul_omit Γ hit hq t
  have hO : 0<Γ.omit hit e q t := by
    have hS := hSurvive e
    rw [H] at hS
    exact pos_of_mul_pos_right hS hDp.le
  have hRat : Γ.omit hit e q t/Γ.survive hit e t-1=
      hit e q t/(1-hit e q t) := by
    rw [H]
    field_simp [hO.ne',hDp.ne']
    ring
  rw [hRat,abs_of_nonneg (div_nonneg hj0 hDp.le)]
  exact ((div_le_div_of_nonneg_left hj0 (by norm_num : 0<(1:ℝ)/2) hDen).trans
    (div_le_div_of_nonneg_right hj (by norm_num))).trans_eq (by ring)

#print axioms effective_proxy_private_omit_common_row_rate
end
end JSP960.TrueFourCycle
