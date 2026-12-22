module

public import TrueFourCycleVolterraAbsorption
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped Interval
noncomputable section

theorem effective_weighted_cut_integral {S M : ℝ} {f : ℝ→ℝ}
    (hM : 0≤M) (hf : Continuous f)
    (h : ∀ u∈Icc 0 S, f u≤M*Real.exp u) :
    ∀ u∈Icc 0 S, (∫ v in (0:ℝ)..u,f v)≤M*Real.exp u := by
  intro u hu
  calc
    _ ≤ ∫ v in (0:ℝ)..u,M*Real.exp v :=
      intervalIntegral.integral_mono_on (μ:=volume) hu.1 (hf.intervalIntegrable 0 u)
        ((continuous_const.mul Real.continuous_exp).intervalIntegrable 0 u)
        (fun v hv=>h v ⟨hv.1,hv.2.trans hu.2⟩)
    _ = M*(Real.exp u-1) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _=>Real.hasDerivAt_exp x) (Real.continuous_exp.intervalIntegrable 0 u),Real.exp_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hM

set_option maxHeartbeats 3200000 in
/-- The exact shape of proxy (19) and (20). The terminal normalizing
private singleton factor can be restored after these inequalities. -/
theorem effective_resource_proxy_absorption {S P c d e A B : ℝ} {X Y : ℝ→ℝ}
    (hS : 0≤S) (hP : 0≤P) (hc : 0≤c) (hd : 0≤d) (he : 0≤e) (hB : 0≤B)
    (heSmall : e≤1/2) (hSmall : P*d+2*P*c*e≤1/2)
    (hX : Continuous X) (hY : Continuous Y)
    (hXp : ∀ u∈Icc 0 S,0≤X u) (hYp : ∀ u∈Icc 0 S,0≤Y u)
    (hMain : ∀ u∈Icc 0 S,X u≤ P*∫ v in (0:ℝ)..u,B*Real.exp v+c*Y v+d*X v)
    (hAux : ∀ u∈Icc 0 S,Y u≤ A*Real.exp u+e*∫ v in (0:ℝ)..u,X v+Y v) :
    ∀ u∈Icc 0 S,X u≤2*P*(B+2*c*A)*Real.exp u := by
  let x := fun u=>X u/Real.exp u
  let y := fun u=>Y u/Real.exp u
  have hxc : Continuous x := hX.div Real.continuous_exp (fun u=>(Real.exp_pos u).ne')
  have hyc : Continuous y := hY.div Real.continuous_exp (fun u=>(Real.exp_pos u).ne')
  have hn : (Icc (0:ℝ) S).Nonempty := ⟨0,le_rfl,hS⟩
  obtain ⟨a,ha,hx⟩ := isCompact_Icc.exists_isMaxOn hn hxc.continuousOn
  obtain ⟨b,hb,hy⟩ := isCompact_Icc.exists_isMaxOn hn hyc.continuousOn
  let M := x a
  let L := y b
  have hM₀ : 0≤M := div_nonneg (hXp a ha) (Real.exp_pos _).le
  have hL₀ : 0≤L := div_nonneg (hYp b hb) (Real.exp_pos _).le
  have hM (u : ℝ) (hu : u∈Icc 0 S) : X u≤M*Real.exp u :=
    (div_le_iff₀ (Real.exp_pos u)).mp (hx hu)
  have hL (u : ℝ) (hu : u∈Icc 0 S) : Y u≤L*Real.exp u :=
    (div_le_iff₀ (Real.exp_pos u)).mp (hy hu)
  have hI₁ := effective_weighted_cut_integral (S:=S) (M:=M+L) (f:=fun u=>X u+Y u)
    (by positivity) (hX.add hY) (fun u hu=>
      (add_le_add (hM u hu) (hL u hu)).trans_eq (by ring))
  have hI₂ := effective_weighted_cut_integral (S:=S) (M:=B+c*L+d*M)
    (f:=fun v=>B*Real.exp v+c*Y v+d*X v) (by positivity)
    (((continuous_const.mul Real.continuous_exp).add (continuous_const.mul hY)).add
      (continuous_const.mul hX))
    (fun u hu=>(add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left (hL u hu) hc) _)
      (mul_le_mul_of_nonneg_left (hM u hu) hd)).trans_eq (by ring))
  have hLraw : L≤A+e*(M+L) := by
    apply (div_le_iff₀ (Real.exp_pos b)).mpr
    exact ((hAux b hb).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hI₁ b hb) he) _)).trans_eq
      (by ring)
  have hL' : L≤2*(A+e*M) := by
    nlinarith only [hLraw,mul_le_mul_of_nonneg_right heSmall hL₀]
  have hMraw : M≤P*(B+c*L+d*M) := by
    apply (div_le_iff₀ (Real.exp_pos a)).mpr
    exact ((hMain a ha).trans (mul_le_mul_of_nonneg_left (hI₂ a ha) hP)).trans_eq (by ring)
  have hM' : M≤P*(B+2*c*A)+(P*d+2*P*c*e)*M :=
    (hMraw.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hL' hc) B) _) hP)).trans_eq (by ring)
  have hBound : M≤2*P*(B+2*c*A) := by nlinarith only [hM',mul_le_mul_of_nonneg_right hSmall hM₀]
  intro u hu
  exact (hM u hu).trans (mul_le_mul_of_nonneg_right hBound (Real.exp_pos _).le)

#print axioms effective_resource_proxy_absorption
end
end JSP960.TrueFourCycle
