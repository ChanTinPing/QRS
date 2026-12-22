module

public import TrueFourCycleEffectiveSharedSpokePacked
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

theorem effective_spoke_kernel_integrable {L k l : ℕ} (h : k+l=L)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ) :
    Integrable (effectiveVertexMeetingMarkKernel h ν t s) (Measure.pi μ) := by
  let J := effectiveJointMarkWeight ν k l t s
  let A := effectiveLeftMarkWeight ν k t
  let B := effectiveRightMarkWeight ν l s
  have hK : effectiveVertexMeetingMarkKernel h ν t s = fun x=>J x-A x*B x :=
    funext (fun x=>(effective_vertex_joint_minus_product_mark_weight h x t s ν).symm)
  rw [hK]
  apply (integrable_const (μ:=Measure.pi μ) (2:ℝ)).mono'
    (((effective_joint_mark_weight_measurable ν k l t s).sub
      ((effective_left_mark_weight_measurable ν k t).mul
        (effective_right_mark_weight_measurable ν l s))).aestronglyMeasurable)
  filter_upwards [] with x
  have hJ := effective_joint_mark_weight_bounds ν k l t s x
  have hA := effective_left_mark_weight_bounds ν k t x
  have hB := effective_right_mark_weight_bounds ν l s x
  have hAB : A x*B x≤1 := ((mul_le_of_le_one_left hB.1 hA.2).trans hB.2)
  have hAB0 : 0≤A x*B x := mul_nonneg hA.1 hB.1
  change ‖J x-A x*B x‖≤2
  rw [Real.norm_eq_abs,abs_le]
  change 0≤J x ∧ J x≤1 at hJ
  exact ⟨by linarith,by linarith⟩

theorem effective_interior_spoke_conditional_arm_integral {L p q : ℕ} (h : p+1+(q+1)=L)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ) :
    let μL : Fin (p+1)→Measure ℝ := fun i=>μ (effectiveSpokeClockEquiv h (.inl i))
    let μR : Fin (q+1)→Measure ℝ := fun i=>μ (effectiveSpokeClockEquiv h (.inr i))
    (∫ w,effectiveVertexMeetingMarkKernel h ν t s w ∂Measure.pi μ) =
      ∫ a,∫ b, effectiveSpokeCenter h ν t s a b *
        (∫ x,effectiveSpokeLeftArm ν t a x ∂
          Measure.pi (fun i : Fin p=>μL (effectiveLastClockIndex p (.inl i)))) *
        (∫ y,effectiveSpokeRightArm ν s b y ∂
          Measure.pi (fun i : Fin q=>μR (effectiveLastClockIndex q (.inl i))))
        ∂μR (Fin.last q) ∂μL (Fin.last p) := by
  dsimp only
  let μL : Fin (p+1)→Measure ℝ := fun i=>μ (effectiveSpokeClockEquiv h (.inl i))
  let μR : Fin (q+1)→Measure ℝ := fun i=>μ (effectiveSpokeClockEquiv h (.inr i))
  let X := Measure.pi (fun i : Fin p=>μL (effectiveLastClockIndex p (.inl i)))
  let Y := Measure.pi (fun i : Fin q=>μR (effectiveLastClockIndex q (.inl i)))
  let e := effectiveInteriorSpokeClockData h
  let f := fun a (x : Fin p→ℝ)=>effectiveSpokeLeftArm ν t a x
  let g := fun b (y : Fin q→ℝ)=>effectiveSpokeRightArm ν s b y
  let c := effectiveSpokeCenter h ν t s
  let K := fun w : EffectiveInteriorSpokeClockData p q=>c w.2.1 w.2.2.1*f w.2.1 w.1*g w.2.2.1 w.2.2.2
  have hK : effectiveVertexMeetingMarkKernel h ν t s = K ∘ e :=
    funext (effective_interior_spoke_packed_integrand h ν t s)
  have hPres := effective_interior_spoke_clock_data_preserves h μ
  have hg := effective_spoke_kernel_integrable h μ ν t s
  rw [hK] at hg
  have hInt : Integrable K (X.prod ((μL (Fin.last p)).prod ((μR (Fin.last q)).prod Y))) :=
    (hPres.integrable_comp_emb e.measurableEmbedding).mp hg
  rw [hK]
  change (∫ w,K (e w) ∂Measure.pi μ)=_
  rw [hPres.integral_comp' K]
  exact effective_two_time_spoke_conditional_fubini X (μL (Fin.last p)) (μR (Fin.last q)) Y f g c hInt

#print axioms effective_interior_spoke_conditional_arm_integral
end
end JSP960.TrueFourCycle
