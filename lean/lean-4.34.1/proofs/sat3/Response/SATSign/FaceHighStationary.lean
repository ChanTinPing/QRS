module

public import Response.SATSign.FaceHighPressureRows
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SAT

theorem highBlueR_mixed (d : ℝ) (Γ : ChannelLaw) (j t : ℕ) :
    highBlueR d Γ j t=d*(mixed Γ j t^2-mixed Γ (j+1) t^2) := by
  let F (u : Input) := u.2.val*(1-u.2.val)^j*(1-u.1.val)^t
  have hF : Measurable F := by unfold F; fun_prop
  unfold highBlueR
  change d*(∫ u,F u ∂(coupled Γ Γ).map (pairWith avoid))=_
  rw [integral_map_of_stronglyMeasurable (pair_cont avoid_cont).measurable hF.stronglyMeasurable]
  congr 1
  have he (u : Input×Input) : F (pairWith avoid u)=
      mono j t u.1*mono j t u.2-mono (j+1) t u.1*mono (j+1) t u.2 := by
    unfold F pairWith avoid stay mono
    dsimp only
    simp only [sub_sub_cancel,mul_pow,pow_succ _ j]
    ring
  simp only [he]
  have hi (m : ℕ) : Integrable (mono m t) Γ.toMeasure := compact_int (by unfold mono; fun_prop)
  unfold coupled
  rw [integral_sub ((hi j).mul_prod (hi j)) ((hi (j+1)).mul_prod (hi (j+1))),
    integral_prod_mul,integral_prod_mul]
  simp only [mixed,pow_two]

/-- The true stationary common-warning restriction; its parameters are
the exact mark intensities and the opposite true prior's coefficients.
The finite extent T is a lower price, not a truncation hypothesis. -/
theorem highBlue_stationary_cut {prior : Law} {Γ : ChannelLaw} {d : ℝ}
    (hr : Regular prior) (hCal : Calibrated prior Γ) (hd : 0≤d)
    (hfix : scalar d prior=prior)
    {M : ℝ} (hM : (∫ u,like u*((report u.1.2 u.2.2).val)^2 ∂stars d Γ)=M)
    (hm : 0<1-2*(∫ x:UnitInterval,x.val ∂prior.toMeasure)) (J T : ℕ) :
    let m := ∫ x : UnitInterval,x.val ∂prior.toMeasure
    let H := 1-2*m
    let p := highBluePoissonHit d Γ
    let δ := fun j=>highBlueFiniteDelta d Γ (armPrior d prior) j T
    H*p 1+δ 1+(p 1*(H*p 2+δ 2)+p 2*δ 1)/2+
      (∑ j∈range J,(H*p (j+2)+δ (j+2))^2/H) ≤m-M := by
  let p (j : ℕ) := if j=0 then 0 else highBluePoissonHit d Γ j
  let q (j : ℕ) := if j=0 then 0 else highBlueFiniteDelta d Γ (armPrior d prior) j T
  let row := highWarningRow (armPair d Γ).toMeasure highArmPosterior highArmPrior
  have hp (j : ℕ) : 0≤p j := by
    unfold p
    split_ifs
    · rfl
    · exact highBluePoissonHit_nonneg hd Γ j
  have hq (j : ℕ) : 0≤q j := by
    unfold q
    split_ifs
    · rfl
    · exact highBlueFiniteDelta_nonneg hd Γ _ j T
  have hrow (t : ℕ) : 0≤row 0 t := by
    unfold row highWarningRow highArmPosterior highArmPrior
    exact integral_nonneg fun u=>mul_nonneg (mul_nonneg u.2.property.1
      (pow_nonneg (sub_nonneg.2 u.2.property.2) _)) (pow_nonneg (sub_nonneg.2 u.1.property.2) _)
  have hC (j t : ℕ) : p j*row 0 t≤row j t := by
    by_cases h : j=0
    · subst j
      simpa only [p,ite_eq_left rfl,zero_mul] using hrow t
    · simp only [p,ite_eq_right h]
      exact (highBlue_pressureRows hr hCal hd (Nat.pos_of_ne_zero h) T).1 t
  have hE (j : ℕ) : q j≤∑' t,(row j t-p j*row 0 t)*row 0 t := by
    by_cases h : j=0
    · subst j
      simp only [p,q,ite_eq_left rfl,zero_mul,sub_zero]
      exact tsum_nonneg fun t=>mul_nonneg (hrow t) (hrow t)
    · simp only [p,q,ite_eq_right h]
      exact (highBlue_pressureRows hr hCal hd (Nat.pos_of_ne_zero h) T).2
  simpa [p,q] using highWarning_actual_arms hr hCal hd hfix hM p q hp hq J hm hC hE

#print axioms highBlue_stationary_cut
#print axioms highBlueR_mixed

end Response.SATSign
