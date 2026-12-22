module

public import TrueFourCycleEffectiveSignedResourceProxyPathDeadlineRelative
public import TrueFourCycleEffectiveProbeEvent
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

theorem effective_proxy_joint_mark_weight_relative {L : ℕ} (k l : ℕ)
    (a b : EffectivePathLifeKey L→Measure ℝ)
    [∀ j,IsProbabilityMeasure (a j)] [∀ j,IsProbabilityMeasure (b j)]
    (marks : Fin L→ℝ) (hm : ∀ i,marks i∈Icc (0:ℝ) 1)
    {t s δ : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) (hδ : 0≤δ)
    (hRel : ∀ i z,z∈Icc (0:ℝ) 1 →
      |offLifetimeTail (a i) z-offLifetimeTail (b i) z|≤δ*offLifetimeTail (b i) z)
    (hPow : (1+δ)^(Fintype.card (EffectivePathLifeKey L))≤2) :
    |effectiveJointMarkWeight a k l t s marks-effectiveJointMarkWeight b k l t s marks|≤
      (2*(Fintype.card (EffectivePathLifeKey L):ℝ)*δ)*effectiveJointMarkWeight b k l t s marks := by
  classical
  by_cases hO : EffectiveOrderedMarkPrefix marks k t ∧
      EffectiveOrderedMarkPrefix (fun j=>marks j.rev) l s
  · let D (i : EffectivePathLifeKey L) :=
      effectiveDeadlineMerge (effectiveLeftDeadline marks k t i)
        (effectiveRightDeadline marks l s i)
    have hD i z (h : D i=some z) : z∈Icc (0:ℝ) 1 :=
      effective_proxy_deadline_merge_in_unit _ _
        (fun _ hX=>effective_proxy_left_deadline_in_unit marks k ht hm i hX)
        (fun _ hX=>effective_proxy_left_deadline_in_unit (fun j=>marks j.rev) l hs
          (fun j=>hm j.rev) (effectivePathLifeRev i) hX) h
    let X i := effectiveDeadlineTail (a i) (D i)
    let Y i := effectiveDeadlineTail (b i) (D i)
    have hx (i) : 0≤X i := (effective_deadline_tail_bounds (a i) (D i)).1
    have hy (i) : 0≤Y i := (effective_deadline_tail_bounds (b i) (D i)).1
    have hXY i : |X i-Y i|≤δ*Y i :=
      effective_proxy_deadline_tail_relative (a i) (b i) hδ (hRel i) (D i) (hD i)
    unfold effectiveJointMarkWeight
    simp only [ite_eq_left hO]
    change |(∏ i,X i)-(∏ i,Y i)|≤_*_
    have H := effective_positive_word_relative_perturbation univ X Y hδ
      (fun i _=>hx i) (fun i _=>hy i) (fun i _=>hXY i)
    have hLin := effective_port_factor_bernstein_linear hδ
      (univ : Finset (EffectivePathLifeKey L)).card (by simpa only [card_univ] using hPow)
    simpa only [card_univ] using H.trans
      (mul_le_mul_of_nonneg_right hLin (prod_nonneg fun i _=>hy i))
  · simp [effectiveJointMarkWeight,hO]

/-- Integrated relative comparison for the shared-mark joint sector.
The right-hand side contains the reference joint *probability*, not
an unconditional norm or an independent mark allocation. -/
theorem effective_proxy_joint_probe_integral_rebase {L : ℕ} (k l : ℕ)
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (hMark : ∀ᵐ x ∂Measure.pi μ,∀ j,x j∈Icc (0:ℝ) 1)
    (a b : EffectivePathLifeKey L→Measure ℝ)
    [∀ j,IsProbabilityMeasure (a j)] [∀ j,IsProbabilityMeasure (b j)]
    {t s δ : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) (hδ : 0≤δ)
    (hRel : ∀ i z,z∈Icc (0:ℝ) 1 →
      |offLifetimeTail (a i) z-offLifetimeTail (b i) z|≤δ*offLifetimeTail (b i) z)
    (hPow : (1+δ)^(Fintype.card (EffectivePathLifeKey L))≤2) :
    let Pa := (Measure.pi μ).prod (Measure.pi a)
    let Pb := (Measure.pi μ).prod (Measure.pi b)
    let E := EffectiveJointProbeEvent k l t s
    |(Pa E).toReal-(Pb E).toReal|≤
      (2*(Fintype.card (EffectivePathLifeKey L):ℝ)*δ)*(Pb E).toReal := by
  dsimp only
  rw [effective_probe_joint_probability_integral k l t s μ a,
    effective_probe_joint_probability_integral k l t s μ b]
  let M := Measure.pi μ
  let K := 2*(Fintype.card (EffectivePathLifeKey L):ℝ)*δ
  have hI (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] :
      Integrable (effectiveJointMarkWeight ν k l t s) M := by
    apply (integrable_const (μ:=M) (1:ℝ)).mono'
      (effective_joint_mark_weight_measurable ν k l t s).aestronglyMeasurable
    filter_upwards [] with x
    have H := effective_joint_mark_weight_bounds ν k l t s x
    simpa [Real.norm_eq_abs,abs_of_nonneg H.1] using H.2
  have hPt : ∀ᵐ x ∂M,|effectiveJointMarkWeight a k l t s x-effectiveJointMarkWeight b k l t s x|≤
      K*effectiveJointMarkWeight b k l t s x := by
    filter_upwards [hMark] with x hx
    exact effective_proxy_joint_mark_weight_relative k l a b x hx ht hs hδ hRel hPow
  calc
    _ = |∫ x,effectiveJointMarkWeight a k l t s x-effectiveJointMarkWeight b k l t s x ∂M| :=
      congrArg abs (integral_sub (hI a) (hI b)).symm
    _ ≤ ∫ x,|effectiveJointMarkWeight a k l t s x-effectiveJointMarkWeight b k l t s x| ∂M :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x,K*effectiveJointMarkWeight b k l t s x ∂M :=
      integral_mono_ae ((hI a).sub (hI b)).abs ((hI b).const_mul K) hPt
    _ = _ := by rw [integral_const_mul]

#print axioms effective_proxy_joint_probe_integral_rebase
end
end JSP960.TrueFourCycle
