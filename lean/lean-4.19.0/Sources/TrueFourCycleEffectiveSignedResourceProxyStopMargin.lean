module

public import TrueFourCycleEffectiveSignedResourceProxyAbsorb
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped Interval
noncomputable section

theorem effective_proxy_exp3_integral {S M : ℝ} {f : ℝ→ℝ}
    (hM : 0≤M) (hf : Continuous f)
    (h : ∀ u∈Icc 0 S,f u≤M*Real.exp (3*u)) :
    ∀ u∈Icc 0 S,(∫ v in (0:ℝ)..u,f v)≤M*Real.exp (3*u)/3 := by
  intro u hu
  have hC : Continuous (fun v : ℝ=>M*Real.exp (3*v)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hD (t : ℝ) : HasDerivAt (fun v : ℝ=>M*Real.exp (3*v)/3) (M*Real.exp (3*t)) t := by
    have hLinear : HasDerivAt (fun x : ℝ => 3*x) 3 t := by
      simpa using (hasDerivAt_id t).const_mul 3
    convert (hLinear.exp.const_mul M).div_const 3 using 1
    ring
  calc
    _ ≤ ∫ v in (0:ℝ)..u,M*Real.exp (3*v) :=
      intervalIntegral.integral_mono_on (μ:=volume) hu.1 (hf.intervalIntegrable 0 u)
        (hC.intervalIntegrable 0 u) (fun v hv=>h v ⟨hv.1,hv.2.trans hu.2⟩)
    _ = M*Real.exp (3*u)/3-M/3 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hD t) (hC.intervalIntegrable 0 u)]
      simp
    _ ≤ _ := sub_le_self _ (by positivity)

set_option maxHeartbeats 4100000 in
/-- Stopped proxy sup bootstrap with the e^{3u} envelope of the *unsigned*
local source. Keeping the exact 1/3 resolvent factor avoids a loss of a
power of D at the thin-cut endpoint. -/
theorem effective_proxy_stopped_margin {S c e A B : ℝ} {X Y : ℝ→ℝ}
    (hS : 0≤S) (hc : 0≤c) (he : 0≤e) (hB : 0≤B) (he₁ : e≤1) (hce : c*e≤1/4)
    (hX : Continuous X) (hY : Continuous Y)
    (hXp : ∀ u∈Icc 0 S,0≤X u) (hYp : ∀ u∈Icc 0 S,0≤Y u)
    (hMain : ∀ u∈Icc 0 S,X u≤∫ v in (0:ℝ)..u,B*Real.exp (3*v)+c*Y v+(5/2)*X v)
    (hAux : ∀ u∈Icc 0 S,Y u≤A*Real.exp (3*u)+e*∫ v in (0:ℝ)..u,X v+Y v) :
    ∀ u∈Icc 0 S,
      X u≤4*(B+2*c*A)*Real.exp (3*u) ∧
      Y u≤(2*A+(8*e/3)*(B+2*c*A))*Real.exp (3*u) := by
  let x := fun u=>X u/Real.exp (3*u)
  let y := fun u=>Y u/Real.exp (3*u)
  have hEx : Continuous (fun u : ℝ=>Real.exp (3*u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hxc : Continuous x := hX.div hEx (fun u=>(Real.exp_pos (3*u)).ne')
  have hyc : Continuous y := hY.div hEx (fun u=>(Real.exp_pos (3*u)).ne')
  have hn : (Icc (0:ℝ) S).Nonempty := ⟨0,le_rfl,hS⟩
  obtain ⟨a,ha,hx⟩ := isCompact_Icc.exists_isMaxOn hn hxc.continuousOn
  obtain ⟨b,hb,hy⟩ := isCompact_Icc.exists_isMaxOn hn hyc.continuousOn
  let M := x a
  let L := y b
  have hM₀ : 0≤M := div_nonneg (hXp a ha) (Real.exp_pos _).le
  have hL₀ : 0≤L := div_nonneg (hYp b hb) (Real.exp_pos _).le
  have hM (u : ℝ) (hu : u∈Icc 0 S) : X u≤M*Real.exp (3*u) :=
    (div_le_iff₀ (Real.exp_pos (3*u))).mp (hx hu)
  have hL (u : ℝ) (hu : u∈Icc 0 S) : Y u≤L*Real.exp (3*u) :=
    (div_le_iff₀ (Real.exp_pos (3*u))).mp (hy hu)
  have hI₁ := effective_proxy_exp3_integral (S:=S) (M:=M+L) (f:=fun u=>X u+Y u)
    (by positivity) (hX.add hY) (fun u hu=>
      (add_le_add (hM u hu) (hL u hu)).trans_eq (by ring))
  have hI₂ := effective_proxy_exp3_integral (S:=S) (M:=B+c*L+(5/2)*M)
    (f:=fun v=>B*Real.exp (3*v)+c*Y v+(5/2)*X v) (by positivity)
    (((continuous_const.mul hEx).add (continuous_const.mul hY)).add (continuous_const.mul hX))
    (fun u hu=>(add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left (hL u hu) hc) _)
      (mul_le_mul_of_nonneg_left (hM u hu) (by norm_num))).trans_eq (by ring))
  have hLraw : L≤A+(e/3)*(M+L) := by
    apply (div_le_iff₀ (Real.exp_pos (3*b))).mpr
    exact ((hAux b hb).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hI₁ b hb) he) _)).trans_eq
      (by ring)
  have hAL : 0≤A+e/3*M := by
    have H := mul_le_mul_of_nonneg_right he₁ hL₀
    nlinarith only [hLraw,H,hL₀]
  have hL' : L≤2*(A+(e/3)*M) := by
    nlinarith only [hLraw,mul_le_mul_of_nonneg_right he₁ hL₀,hL₀]
  have hMraw : M≤(B+c*L+(5/2)*M)/3 := by
    apply (div_le_iff₀ (Real.exp_pos (3*a))).mpr
    exact ((hMain a ha).trans (hI₂ a ha)).trans_eq (by ring)
  have hM' : M≤(B+2*c*A)/3+(5/6+2*c*e/9)*M :=
    (hMraw.trans (div_le_div_of_nonneg_right
      (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hL' hc) B) _) (by norm_num))).trans_eq
      (by ring)
  have hCoeff : 5/6+2*c*e/9≤(11/12:ℝ) := by linarith only [hce]
  have hBound : M≤4*(B+2*c*A) := by nlinarith only [hM',mul_le_mul_of_nonneg_right hCoeff hM₀]
  have hBoundL : L≤2*A+(8*e/3)*(B+2*c*A) := by
    have H := mul_le_mul_of_nonneg_left hBound (div_nonneg he (by norm_num : (0:ℝ)≤3))
    nlinarith only [hL',H]
  intro u hu
  exact ⟨(hM u hu).trans (mul_le_mul_of_nonneg_right hBound (Real.exp_pos _).le),
    (hL u hu).trans (mul_le_mul_of_nonneg_right hBoundL (Real.exp_pos _).le)⟩

#print axioms effective_proxy_stopped_margin
end
end JSP960.TrueFourCycle
