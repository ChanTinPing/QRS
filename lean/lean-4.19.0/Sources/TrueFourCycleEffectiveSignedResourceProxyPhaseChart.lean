module

public import TrueFourCycleEffectiveSignedResourceProxyNativePhase
public import TrueFourCycleEffectiveRelativeCoreClamp
public import BookPrivateCavitySameMStaticTrueDegreeGateFiniteCalibration
@[expose] public section

namespace JSP960.TrueFourCycle
open Set JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

theorem effective_proxy_phase_in_closed_unit {D u : ℝ} (hD : 0<D)
    (hu : u∈Icc (0:ℝ) (degreeGateNormHorizon D)) :
    effectiveLinkPhysicalTime D u∈Icc (0:ℝ) 1 := by
  change degreeGateTime D u∈Icc (0:ℝ) 1
  rcases eq_or_lt_of_le hu.1 with h₀|h₀
  · rw [←h₀,degree_gate_normal_time_zero]
    exact ⟨le_rfl,zero_le_one⟩
  rcases eq_or_lt_of_le hu.2 with h₁|h₁
  · rw [h₁,degree_gate_normal_time_final D hD]
    exact ⟨zero_le_one,le_rfl⟩
  exact ⟨(degree_gate_normal_time_interval D u hD ⟨h₀,h₁⟩).1.le,
    (degree_gate_normal_time_interval D u hD ⟨h₀,h₁⟩).2.le⟩

theorem effective_proxy_phase_surj {D t : ℝ} (hD : 0<D) (ht : t∈Icc (0:ℝ) 1) :
    ∃ u∈Icc (0:ℝ) (degreeGateNormHorizon D), effectiveLinkPhysicalTime D u=t := by
  have H := degree_gate_normal_log_clock D t hD ht
  exact ⟨Real.log (1+2*D*t)/2,H.1,H.2⟩

theorem effective_proxy_phase_comp_on {X : Type*} [TopologicalSpace X] {D : ℝ} (hD : 0<D)
    (f : ℝ→X) (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (fun u=>f (effectiveLinkPhysicalTime D u)) (Icc 0 (degreeGateNormHorizon D)) := by
  have hc : Continuous (effectiveLinkPhysicalTime D) := by unfold effectiveLinkPhysicalTime; fun_prop
  exact hf.comp hc.continuousOn (fun _ h=>effective_proxy_phase_in_closed_unit hD h)

theorem effective_proxy_phase_left_exp {D : ℝ} (hD : 0<D) :
    Real.exp (2*degreeGateNormHorizon D)=1+2*D := by
  unfold degreeGateNormHorizon
  rw [show 2*(Real.log (1+2*D)/2)=Real.log (1+2*D) by ring,Real.exp_log (by positivity)]

theorem effective_proxy_phase_cubic_cap {D : ℝ} (hD : 1≤D) :
    Real.exp (3*degreeGateNormHorizon D) ≤ 6*D*Real.sqrt D := by
  let S := degreeGateNormHorizon D
  have hD' : 0<D := zero_lt_one.trans_le hD
  have H₂ : (Real.exp S)^2=1+2*D := by
    rw [sq,←Real.exp_add,show S+S=2*S by ring]
    exact effective_proxy_phase_left_exp hD'
  have hE : Real.exp S≤2*Real.sqrt D := by
    have HS := Real.sq_sqrt hD'.le
    by_contra! h
    have C := mul_self_lt_mul_self (show 0≤2*Real.sqrt D by positivity) h
    nlinarith only [C,H₂,HS,hD]
  rw [show Real.exp (3*S)=(Real.exp S)^2*Real.exp S by
    rw [sq,←Real.exp_add,←Real.exp_add]; congr 1; ring,H₂]
  calc
    _ ≤ (1+2*D)*(2*Real.sqrt D) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_right (show 1+2*D≤3*D by linarith)
        (show 0≤2*Real.sqrt D by positivity)
      nlinarith only [H]

#print axioms effective_proxy_phase_in_closed_unit
#print axioms effective_proxy_phase_cubic_cap
end
end JSP960.TrueFourCycle
