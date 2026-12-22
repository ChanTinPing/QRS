module

public import TrueFourCycleEffectiveSignedResourceProxyPathDeadlineRelative
public import TrueFourCycleEffectiveProbeEvent
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

private theorem effective_proxy_vertex_kernel_integrable {L k l : ℕ} (h : k+l=L)
    (μ : Fin L→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (t s : ℝ) :
    Integrable (effectiveVertexMeetingMarkKernel h ν t s) (Measure.pi μ) := by
  have hEq : effectiveVertexMeetingMarkKernel h ν t s =
      fun x=>effectiveJointMarkWeight ν k l t s x-
        effectiveLeftMarkWeight ν k t x*effectiveRightMarkWeight ν l s x := by
    funext x
    exact (effective_vertex_joint_minus_product_mark_weight h x t s ν).symm
  rw [hEq]
  apply (integrable_const (μ:=Measure.pi μ) (2:ℝ)).mono'
    ((effective_joint_mark_weight_measurable ν k l t s).sub
      ((effective_left_mark_weight_measurable ν k t).mul
        (effective_right_mark_weight_measurable ν l s))).aestronglyMeasurable
  filter_upwards [] with x
  have hJ := effective_joint_mark_weight_bounds ν k l t s x
  have hL := effective_left_mark_weight_bounds ν k t x
  have hR := effective_right_mark_weight_bounds ν l s x
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  change |effectiveJointMarkWeight ν k l t s x| +
    |effectiveLeftMarkWeight ν k t x * effectiveRightMarkWeight ν l s x| ≤ 2
  rw [abs_of_nonneg hJ.1,abs_of_nonneg (mul_nonneg hL.1 hR.1)]
  linarith only [hJ.2,((mul_le_of_le_one_left hR.1 hL.2).trans hR.2)]

/-- Turning the meeting factor into an absolute perturbation costs
only the *positive joint probe probability* of the reference field.
This uses the literal named-mark product and neither replaces the
covariance by an independent product nor divides by its sign. -/
theorem effective_proxy_integrated_spoke_relative_to_joint {L k l : ℕ} (h : k+l=L)
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (hMark : ∀ᵐ x ∂Measure.pi μ,∀ j,x j∈Icc (0:ℝ) 1)
    (a b : EffectivePathLifeKey L→Measure ℝ)
    [∀ j,IsProbabilityMeasure (a j)] [∀ j,IsProbabilityMeasure (b j)]
    {t s δ : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) (hδ : 0≤δ)
    (hRel : ∀ i z,z∈Icc (0:ℝ) 1 →
      |offLifetimeTail (a i) z-offLifetimeTail (b i) z|≤δ*offLifetimeTail (b i) z) :
    let i : EffectivePathLifeKey L := .inl ⟨k,by omega⟩
    let S := univ.erase i
    let M := Measure.pi μ
    (1+δ)^S.card≤2 →
    |(∫ x,effectiveVertexMeetingMarkKernel h a t s x ∂M) -
      (∫ x,effectiveVertexMeetingMarkKernel h b t s x ∂M)|≤
      (2*(S.card:ℝ)*δ*(1+δ)+2*δ)*
        (((Measure.pi μ).prod (Measure.pi b)) (EffectiveJointProbeEvent k l t s)).toReal := by
  intro i S M hPow
  let K := 2*(S.card:ℝ)*δ*(1+δ)+2*δ
  have hJ (x) : (if EffectiveOrderedMarkPrefix x k t ∧ EffectiveOrderedMarkPrefix (fun j=>x j.rev) l s then
      K*offLifetimeTail (b i) (max (effectiveMeetingDeadline x k t)
          (effectiveMeetingDeadline (fun j=>x j.rev) l s))*
        ∏ j∈S,effectiveDeadlineTail (b j)
          (effectiveDeadlineMerge (effectiveLeftDeadline x k t j) (effectiveRightDeadline x l s j))
      else 0) = K*effectiveJointMarkWeight b k l t s x := by
    by_cases ho : EffectiveOrderedMarkPrefix x k t ∧ EffectiveOrderedMarkPrefix (fun j=>x j.rev) l s
    · obtain ⟨hL,hR⟩:=effective_vertex_meeting_deadlines_explicit h x t s
      change effectiveLeftDeadline x k t i=_ at hL
      change effectiveRightDeadline x l s i=_ at hR
      unfold effectiveJointMarkWeight
      simp only [ite_eq_left ho]
      rw [←prod_erase_mul _ _ (mem_univ i),hL,hR]
      simp only [effectiveDeadlineMerge,effectiveDeadlineTail,effectiveDeadlineSet,S,offLifetimeTail]
      ring
    · simp [effectiveJointMarkWeight,ho]
  have hA := effective_proxy_vertex_kernel_integrable h μ a t s
  have hB := effective_proxy_vertex_kernel_integrable h μ b t s
  have hInt : Integrable (effectiveJointMarkWeight b k l t s) M := by
    apply (integrable_const (μ:=M) (1:ℝ)).mono'
      (effective_joint_mark_weight_measurable b k l t s).aestronglyMeasurable
    filter_upwards [] with x
    have H := effective_joint_mark_weight_bounds b k l t s x
    simpa [Real.norm_eq_abs,abs_of_nonneg H.1] using H.2
  have hPt : ∀ᵐ x ∂M,|effectiveVertexMeetingMarkKernel h a t s x -
      effectiveVertexMeetingMarkKernel h b t s x|≤ K*effectiveJointMarkWeight b k l t s x := by
    filter_upwards [hMark] with x hx
    rw [←hJ x]
    exact effective_proxy_vertex_kernel_rebase h a b x hx ht hs hδ hRel hPow
  calc
    _ = |∫ x,effectiveVertexMeetingMarkKernel h a t s x-
          effectiveVertexMeetingMarkKernel h b t s x ∂M| := by rw [integral_sub hA hB]
    _ ≤ ∫ x,|effectiveVertexMeetingMarkKernel h a t s x-
          effectiveVertexMeetingMarkKernel h b t s x| ∂M := abs_integral_le_integral_abs
    _ ≤ ∫ x,K*effectiveJointMarkWeight b k l t s x ∂M :=
      integral_mono_ae (hA.sub hB).abs (hInt.const_mul K) hPt
    _ = _ := by rw [integral_const_mul,←effective_probe_joint_probability_integral k l t s μ b]

#print axioms effective_proxy_integrated_spoke_relative_to_joint
end
end JSP960.TrueFourCycle
