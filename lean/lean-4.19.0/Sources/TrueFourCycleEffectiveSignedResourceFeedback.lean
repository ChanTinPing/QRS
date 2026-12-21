module

public import TrueFourCycleVolterraAbsorption
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped Interval
noncomputable section

set_option maxHeartbeats 2400000 in
/-- A small single-memory term coming from the difference between the exact
resource derivative and the fixed symmetric reference is absorbed together
with the true double-memory Volterra term, not paid anew at each phase. -/
theorem effective_resource_weighted_feedback {S P b c A : ℝ} {X Y : ℝ → ℝ}
    (hS : 0≤S) (hP : 0≤P) (hb : 0≤b) (hc : 0≤c) (hSmall : P*c+P^2*b<1)
    (hX : Continuous X) (hXpos : ∀ u∈Set.Icc 0 S,0≤X u)
    (hMain : ∀ u∈Set.Icc 0 S, X u≤P*(A*Real.exp u+Y u+c*∫ v in (0:ℝ)..u,X v))
    (hAux : ∀ u∈Set.Icc 0 S, Y u≤P*(A*Real.exp u+b*∫ v in (0:ℝ)..u,(u-v)*X v)) :
    ∀ u∈Set.Icc 0 S, X u≤((P+P^2)*A/(1-P*c-P^2*b))*Real.exp u := by
  let W (u : ℝ) := X u/Real.exp u
  have hW : Continuous W := hX.div Real.continuous_exp (fun u=>(Real.exp_pos u).ne')
  obtain ⟨m,hm,hMax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) S).Nonempty from ⟨0,le_rfl,hS⟩) hW.continuousOn
  let M := W m
  have hM₀ : 0≤M := div_nonneg (hXpos _ hm) (Real.exp_pos _).le
  have hM (u : ℝ) (hu : u∈Set.Icc 0 S) : X u≤M*Real.exp u :=
    (div_le_iff₀ (Real.exp_pos u)).mp (hMax hu)
  have hSingle (u : ℝ) (hu : u∈Set.Icc 0 S) :
      (∫ v in (0:ℝ)..u,X v)≤M*Real.exp u := by
    calc
      _ ≤ ∫ v in (0:ℝ)..u,M*Real.exp v :=
        intervalIntegral.integral_mono_on (μ:=volume) hu.1 (hX.intervalIntegrable 0 u)
          ((continuous_const.mul Real.continuous_exp).intervalIntegrable 0 u)
          (fun v hv=>hM v ⟨hv.1,hv.2.trans hu.2⟩)
      _ = M*(Real.exp u-1) := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _=>Real.hasDerivAt_exp x) (Real.continuous_exp.intervalIntegrable 0 u),Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hM₀
  have hDouble (u : ℝ) (hu : u∈Set.Icc 0 S) :
      (∫ v in (0:ℝ)..u,(u-v)*X v)≤M*Real.exp u := by
    have h₁ : Continuous (fun v=>(u-v)*X v) := (continuous_const.sub continuous_id).mul hX
    have h₂ : Continuous (fun v=>(u-v)*(M*Real.exp v)) :=
      (continuous_const.sub continuous_id).mul (continuous_const.mul Real.continuous_exp)
    calc
      _ ≤ ∫ v in (0:ℝ)..u,(u-v)*(M*Real.exp v) :=
        intervalIntegral.integral_mono_on (μ:=volume) hu.1
          (h₁.intervalIntegrable 0 u) (h₂.intervalIntegrable 0 u)
          (fun v hv=>mul_le_mul_of_nonneg_left (hM v ⟨hv.1,hv.2.trans hu.2⟩) (sub_nonneg.mpr hv.2))
      _ = (M*Real.exp u)*(∫ v in (0:ℝ)..u,(u-v)*Real.exp (v-u)) := by
        rw [←intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro v _
        dsimp only
        rw [Real.exp_sub]
        field_simp [(Real.exp_pos u).ne']
        ring
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left (exp_weighted_linear_kernel_le_one hu.1)
          (mul_nonneg hM₀ (Real.exp_pos u).le)
        simpa only [mul_one] using H
  have hAll (u : ℝ) (hu : u∈Set.Icc 0 S) :
      X u≤((P+P^2)*A+(P*c+P^2*b)*M)*Real.exp u := by
    have H := (hMain u hu).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add_left (hAux u hu) _) (mul_le_mul_of_nonneg_left (hSingle u hu) hc)) hP)
    have H' := mul_le_mul_of_nonneg_left (hDouble u hu) (mul_nonneg (sq_nonneg P) hb)
    nlinarith only [H,H']
  have hAt : M≤(P+P^2)*A+(P*c+P^2*b)*M :=
    (div_le_iff₀ (Real.exp_pos m)).mpr (hAll m hm)
  have hBound : M≤(P+P^2)*A/(1-P*c-P^2*b) := by
    apply (le_div_iff₀ (show 0<1-P*c-P^2*b by linarith)).2
    nlinarith only [hAt]
  intro u hu
  exact (hM u hu).trans (mul_le_mul_of_nonneg_right hBound (Real.exp_pos _).le)

#print axioms effective_resource_weighted_feedback
end
end JSP960.TrueFourCycle
