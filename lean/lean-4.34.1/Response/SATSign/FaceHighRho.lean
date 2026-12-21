module

public import Response.SATSign.FaceHighRelax
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset
open Response.ER (UnitInterval Law)
open Response.SAT

/-- Exact global maximum of the polynomial query t↦(1-t)t^n on [0,1]. -/
theorem highBlue_peak (n : ℕ) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    (1-x)*x^n≤(1-1/((n:ℝ)+1))^n/((n:ℝ)+1) := by
  cases n with
  | zero => simpa using hx.1
  | succ n =>
    let m := (n:ℝ)+1
    let a := m/(m+1)
    let f (s : ℝ) := (1-s)*s^(n+1)
    have hm : 0<m := by unfold m; positivity
    have hD : 0<m+1 := by positivity
    have ha : a∈Icc (0:ℝ) 1 :=
      ⟨div_nonneg hm.le hD.le,(div_le_one hD).2 (by linarith)⟩
    have hA : (m+1)*a=m := by rw [mul_comm]; exact div_mul_cancel₀ _ hD.ne'
    have hf : ∀ s,HasDerivAt f (s^n*(m-(m+1)*s)) s := by
      intro s
      have h := ((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).mul ((hasDerivAt_id s).pow (n+1))
      change HasDerivAt f ((0-1)*s^(n+1)+(1-s)*(((n+1:ℕ):ℝ)*s^(n+1-1)*1)) s at h
      rw [show s^n*(m-(m+1)*s)=(0-1)*s^(n+1)+(1-s)*(((n+1:ℕ):ℝ)*s^(n+1-1)*1) by
        simp only [m,Nat.cast_succ,Nat.add_sub_cancel,pow_succ _ n]; ring]
      exact h
    have hCont : Continuous f := by unfold f; fun_prop
    have hL : MonotoneOn f (Icc 0 a) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hCont.continuousOn
        (fun s _=>(hf s).differentiableAt.differentiableWithinAt)
      intro s hs
      have h := interior_subset hs
      rw [(hf s).deriv]
      refine mul_nonneg (pow_nonneg h.1 _) (sub_nonneg.2 ?_)
      nth_rw 2 [← hA]
      exact mul_le_mul_of_nonneg_left h.2 hD.le
    have hU : AntitoneOn f (Icc a 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hCont.continuousOn
        (fun s _=>(hf s).differentiableAt.differentiableWithinAt)
      intro s hs
      have h := interior_subset hs
      rw [(hf s).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (ha.1.trans h.1) _) (sub_nonpos.2 ?_)
      have hV := mul_le_mul_of_nonneg_left h.1 hD.le
      rw [hA] at hV
      exact hV
    have H : f x≤f a := by
      rcases le_total x a with h|h
      · exact hL ⟨hx.1,h⟩ ⟨ha.1,le_rfl⟩ h
      · exact hU ⟨le_rfl,ha.2⟩ ⟨h,hx.2⟩ h
    change f x≤_
    refine H.trans_eq ?_
    have hB : 1-a=1/(m+1) := by unfold a; field_simp [hD.ne']; ring
    have he : a=1-1/(m+1) := by rw [← hB]; ring
    unfold f
    rw [hB,he]
    push_cast
    unfold m
    ring

theorem highBlue_rho_mono {d : ℝ} (hd : 0≤d) (Γ : ChannelLaw) {j : ℕ} (hj : 0<j) :
    highBlueR d Γ j 0≤highBlueR d Γ 1 0 := by
  unfold highBlueR
  simp only [pow_zero,mul_one]
  apply mul_le_mul_of_nonneg_left _ hd
  apply integral_mono (compact_int (by fun_prop)) (compact_int (by fun_prop))
  intro u
  have h := pow_le_pow_of_le_one (sub_nonneg.2 u.2.property.2)
    (sub_le_self _ u.2.property.1) (show 1≤j from hj)
  exact mul_le_mul_of_nonneg_left h u.2.property.1

theorem highBlue_rho_peak {d : ℝ} (hd : 0≤d) (Γ : ChannelLaw) (j : ℕ) :
    highBlueR d Γ (j+1) 0≤
      d*(mixed Γ 1 0)^2*((1-1/((j:ℝ)+1))^j/((j:ℝ)+1)) := by
  let c := (1-1/((j:ℝ)+1))^j/((j:ℝ)+1)
  let P := pushPair avoid_cont Γ Γ
  have H : (∫ u:Input,u.2.val*(1-u.2.val)^(j+1) ∂P.toMeasure)≤
      ∫ u:Input,c*(1-u.2.val) ∂P.toMeasure := by
    apply integral_mono (compact_int (by fun_prop)) (compact_int (by fun_prop))
    intro u
    have h' : 1-u.2.val∈Icc (0:ℝ) 1 := ⟨sub_nonneg.2 u.2.property.2,sub_le_self _ u.2.property.1⟩
    have H := highBlue_peak j h'
    rw [sub_sub_cancel] at H
    have HX := mul_le_mul_of_nonneg_right H h'.1
    change u.2.val*(1-u.2.val)^(j+1)≤c*(1-u.2.val)
    simpa only [pow_succ,mul_assoc,c] using HX
  have hZ : (∫ u:Input,(1-u.2.val) ∂P.toMeasure)=(mixed Γ 1 0)^2 := by
    change (∫ u:Input,(1-u.2.val) ∂(coupled Γ Γ).map (pairWith avoid))=_
    rw [integral_map_of_stronglyMeasurable (pair_cont avoid_cont).measurable
      (by fun_prop : Measurable (fun u:Input=>1-u.2.val)).stronglyMeasurable]
    have he (u : Input×Input) : 1-(pairWith avoid u).2.val=u.1.2.val*u.2.2.val := by
      change 1-(1-u.1.2.val*u.2.2.val)=_
      ring
    simp only [he,coupled,mixed,mono,pow_one,pow_zero,mul_one,pow_two]
    exact integral_prod_mul (fun u:Input=>u.2.val) (fun u:Input=>u.2.val)
  rw [integral_const_mul,hZ] at H
  unfold highBlueR
  simp only [pow_zero,mul_one]
  change d*(∫ u:Input,u.2.val*(1-u.2.val)^(j+1) ∂P.toMeasure)≤_
  exact (mul_le_mul_of_nonneg_left H hd).trans_eq (by unfold c; ring)

theorem highBlue_calibratedMean {prior : Law} {Γ : ChannelLaw} (hCal : Calibrated prior Γ) :
    mixed Γ 1 0=lawMoment prior 1 := by
  have h := highCalibrated_weighted_projection hCal (measurable_const (a:=(1:ℝ)))
  simpa only [mixed,mono,lawMoment,pow_one,pow_zero,mul_one] using h

end Response.SATSign
