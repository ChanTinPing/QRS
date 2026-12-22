module

public import TrueFourCycleEffectiveFactorPathWeights
public import TrueFourCycleEffectiveDysonJointClock
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Matrix
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem effective_arm_convolution_joint_continuous {k : ℕ} (w : Fin k→ℝ→ℝ)
    (hW : ∀ i,Continuous (w i)) :
    Continuous (fun p : ℝ×ℝ=>effectiveArmOrderedConvolution w p.1 p.2) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact effective_clock_interval_joint_continuous
      (fun a t=>w 0 t*effectiveArmOrderedConvolution (fun i : Fin k=>w i.succ) a t)
      (((hW 0).comp continuous_snd).mul (ih _ (fun i=>hW i.succ)))

abbrev effectiveClock := JSP960.BookPrivateCavity.clockMeasure

/-- One exact shared-face joint term in physical time. This theorem
does not take absolute values and does not impose that the labels on
the two arms be distinct. On simple labels it is the actual effective
probe term; other labels define the unrestricted extension. -/
theorem effective_factor_path_joint_convolution {I : Type*} {L : ℕ} (j : Fin L)
    (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (m i)] [∀ i k,IsProbabilityMeasure (r i k)]
    (hSym : ∀ i k,r i k=r k i)
    (u v : I) (x : Fin j.val→I) (y : Fin j.rev.val→I)
    (t s : ℝ) (ht : t≤1) (hs : s≤1) :
    let P := effectiveFactorAssemble j u v x y
    let ν := effectiveLabelPathLifetimes P m r
    let W := effectiveLifetimeTransition m r
    (((Measure.pi fun _ : Fin L=>effectiveClock).prod (Measure.pi ν))
      (EffectiveJointProbeEvent (j.val+1) (j.rev.val+1) t s)).toReal =
      ∫ z, if z<t ∧ z<s then
        (offLifetimeTail (m u) t*offLifetimeTail (m v) s) *
        (effectiveArmOrderedConvolution (effectiveWalkStep W u x) z t *
          effectiveLifetimeCentral r z (effectiveWalkTarget u x) (effectiveWalkTarget v y) *
          effectiveArmOrderedConvolution (effectiveWalkStep W v y) z s)
        else 0 ∂effectiveClock := by
  dsimp only
  let P := effectiveFactorAssemble j u v x y
  let ν := effectiveLabelPathLifetimes P m r
  let W := effectiveLifetimeTransition m r
  rw [effective_shared_mark_conditional_arm_probability j (fun _=>effectiveClock) ν t s]
  have hp0 : P 0=u := (effectiveFixedFactorVerticesEquiv j u v (x,y)).2.1
  have hp1 : P (Fin.last L)=v := (effectiveFixedFactorVerticesEquiv j u v (x,y)).2.2
  have hL : effectiveLeftRimWeight j ν = effectiveWalkStep W u x :=
    effective_factor_left_steps j m r u v x y
  have hR : effectiveRightRimWeight j ν = effectiveWalkStep W v y :=
    effective_factor_right_steps j m r u v x y hSym
  have hCent : ν (.inr j) = r (effectiveWalkTarget u x) (effectiveWalkTarget v y) :=
    effective_factor_center_lifetime j m r u v x y
  have hU : ∀ᵐ z ∂effectiveClock, z∈Ioc (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  apply integral_congr_ae
  filter_upwards [hU] with z hz
  obtain ⟨hL',hR'⟩ := effective_shared_conditional_arm_mass_chart j ν t s z
  rw [hL',hR',hL,hR,effectiveSharedCenterWeight,hCent]
  have hN0 : ν (.inl 0) = m u := congrArg m hp0
  have hN1 : ν (.inl (Fin.last L)) = m v := congrArg m hp1
  rw [hN0,hN1]
  by_cases hcz : z<t ∧ z<s
  · rw [ite_eq_left hcz,ite_eq_left hcz]
    rw [effective_uniform_arm_eq_ordered_convolution _ (effective_lifetime_walk_weight_measurable m r u x)
        (effective_lifetime_walk_weight_abs m r u x) hz.1.le hcz.1.le ht,
      effective_uniform_arm_eq_ordered_convolution _ (effective_lifetime_walk_weight_measurable m r v y)
        (effective_lifetime_walk_weight_abs m r v y) hz.1.le hcz.2.le hs]
    unfold effectiveLifetimeCentral
    ring
  · simp only [ite_eq_right hcz,zero_mul]

#print axioms effective_factor_path_joint_convolution
end
end JSP960.TrueFourCycle
