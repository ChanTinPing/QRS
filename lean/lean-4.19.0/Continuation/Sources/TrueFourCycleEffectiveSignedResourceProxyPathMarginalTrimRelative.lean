module

public import TrueFourCycleEffectiveSignedResourceProxyPathDeadlineRelative
public import TrueFourCycleEffectiveProbeMarginals
public import TrueFourCycleEffectiveIntegratedVertexAuto
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

theorem effective_proxy_left_mark_weight_relative {L : ℕ} (k : ℕ)
    (a b : EffectivePathLifeKey L→Measure ℝ)
    [∀ j,IsProbabilityMeasure (a j)] [∀ j,IsProbabilityMeasure (b j)]
    (marks : Fin L→ℝ) (hm : ∀ i,marks i∈Icc (0:ℝ) 1)
    {t δ : ℝ} (ht : t∈Icc (0:ℝ) 1) (hδ : 0≤δ)
    (hRel : ∀ i z,z∈Icc (0:ℝ) 1 →
      |offLifetimeTail (a i) z-offLifetimeTail (b i) z|≤δ*offLifetimeTail (b i) z)
    (hPow : (1+δ)^(Fintype.card (EffectivePathLifeKey L))≤2) :
    |effectiveLeftMarkWeight a k t marks-effectiveLeftMarkWeight b k t marks|≤
      (2*(Fintype.card (EffectivePathLifeKey L):ℝ)*δ)*effectiveLeftMarkWeight b k t marks := by
  classical
  by_cases hO : EffectiveOrderedMarkPrefix marks k t
  · let D (i : EffectivePathLifeKey L) := effectiveLeftDeadline marks k t i
    have hD i z (hz : D i=some z) : z∈Icc (0:ℝ) 1 :=
      effective_proxy_left_deadline_in_unit marks k ht hm i hz
    let X i := effectiveDeadlineTail (a i) (D i)
    let Y i := effectiveDeadlineTail (b i) (D i)
    have hx (i) : 0≤X i := (effective_deadline_tail_bounds (a i) (D i)).1
    have hy (i) : 0≤Y i := (effective_deadline_tail_bounds (b i) (D i)).1
    have hXY i : |X i-Y i|≤δ*Y i :=
      effective_proxy_deadline_tail_relative (a i) (b i) hδ (hRel i) (D i) (hD i)
    unfold effectiveLeftMarkWeight
    simp only [ite_eq_left hO]
    change |(∏ i,X i)-(∏ i,Y i)|≤_*_
    have H := effective_positive_word_relative_perturbation univ X Y hδ
      (fun i _=>hx i) (fun i _=>hy i) (fun i _=>hXY i)
    have hLin := effective_port_factor_bernstein_linear hδ
      (univ : Finset (EffectivePathLifeKey L)).card (by simpa only [card_univ] using hPow)
    simpa only [card_univ] using H.trans
      (mul_le_mul_of_nonneg_right hLin (prod_nonneg fun i _=>hy i))
  · simp [effectiveLeftMarkWeight,hO]

theorem effective_proxy_left_probe_integral_rebase {L : ℕ} (k : ℕ)
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (hMark : ∀ᵐ x ∂Measure.pi μ,∀ j,x j∈Icc (0:ℝ) 1)
    (a b : EffectivePathLifeKey L→Measure ℝ)
    [∀ j,IsProbabilityMeasure (a j)] [∀ j,IsProbabilityMeasure (b j)]
    {t δ : ℝ} (ht : t∈Icc (0:ℝ) 1) (hδ : 0≤δ)
    (hRel : ∀ i z,z∈Icc (0:ℝ) 1 →
      |offLifetimeTail (a i) z-offLifetimeTail (b i) z|≤δ*offLifetimeTail (b i) z)
    (hPow : (1+δ)^(Fintype.card (EffectivePathLifeKey L))≤2) :
    let Pa := (Measure.pi μ).prod (Measure.pi a)
    let Pb := (Measure.pi μ).prod (Measure.pi b)
    let E := EffectiveLeftProbeEvent k t
    |(Pa E).toReal-(Pb E).toReal|≤
      (2*(Fintype.card (EffectivePathLifeKey L):ℝ)*δ)*(Pb E).toReal := by
  dsimp only
  rw [effective_probe_left_probability_integral k t μ a,
    effective_probe_left_probability_integral k t μ b]
  let M := Measure.pi μ
  let K := 2*(Fintype.card (EffectivePathLifeKey L):ℝ)*δ
  have hI (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] :
      Integrable (effectiveLeftMarkWeight ν k t) M := by
    apply (integrable_const (μ:=M) (1:ℝ)).mono'
      (effective_left_mark_weight_measurable ν k t).aestronglyMeasurable
    filter_upwards [] with x
    have H := effective_left_mark_weight_bounds ν k t x
    simpa [Real.norm_eq_abs,abs_of_nonneg H.1] using H.2
  have hPt : ∀ᵐ x ∂M,|effectiveLeftMarkWeight a k t x-effectiveLeftMarkWeight b k t x|≤
      K*effectiveLeftMarkWeight b k t x := by
    filter_upwards [hMark] with x hx
    exact effective_proxy_left_mark_weight_relative k a b x hx ht hδ hRel hPow
  calc
    _ = |∫ x,effectiveLeftMarkWeight a k t x-effectiveLeftMarkWeight b k t x ∂M| :=
      congrArg abs (integral_sub (hI a) (hI b)).symm
    _ ≤ ∫ x,|effectiveLeftMarkWeight a k t x-effectiveLeftMarkWeight b k t x| ∂M :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x,K*effectiveLeftMarkWeight b k t x ∂M :=
      integral_mono_ae ((hI a).sub (hI b)).abs ((hI b).const_mul K) hPt
    _ = _ := by rw [integral_const_mul]

theorem effective_proxy_right_mark_weight_relative {L : ℕ} (k : ℕ)
    (a b : EffectivePathLifeKey L→Measure ℝ)
    [∀ j,IsProbabilityMeasure (a j)] [∀ j,IsProbabilityMeasure (b j)]
    (marks : Fin L→ℝ) (hm : ∀ i,marks i∈Icc (0:ℝ) 1)
    {t δ : ℝ} (ht : t∈Icc (0:ℝ) 1) (hδ : 0≤δ)
    (hRel : ∀ i z,z∈Icc (0:ℝ) 1 →
      |offLifetimeTail (a i) z-offLifetimeTail (b i) z|≤δ*offLifetimeTail (b i) z)
    (hPow : (1+δ)^(Fintype.card (EffectivePathLifeKey L))≤2) :
    |effectiveRightMarkWeight a k t marks-effectiveRightMarkWeight b k t marks|≤
      (2*(Fintype.card (EffectivePathLifeKey L):ℝ)*δ)*effectiveRightMarkWeight b k t marks := by
  classical
  by_cases hO : EffectiveOrderedMarkPrefix (fun j=>marks j.rev) k t
  · let D (i : EffectivePathLifeKey L) := effectiveRightDeadline marks k t i
    have hD i z (hz : D i=some z) : z∈Icc (0:ℝ) 1 :=
      effective_proxy_left_deadline_in_unit (fun j=>marks j.rev) k ht (fun j=>hm j.rev) (effectivePathLifeRev i) hz
    let X i := effectiveDeadlineTail (a i) (D i)
    let Y i := effectiveDeadlineTail (b i) (D i)
    have hx (i) : 0≤X i := (effective_deadline_tail_bounds (a i) (D i)).1
    have hy (i) : 0≤Y i := (effective_deadline_tail_bounds (b i) (D i)).1
    have hXY i : |X i-Y i|≤δ*Y i :=
      effective_proxy_deadline_tail_relative (a i) (b i) hδ (hRel i) (D i) (hD i)
    unfold effectiveRightMarkWeight
    simp only [ite_eq_left hO]
    change |(∏ i,X i)-(∏ i,Y i)|≤_*_
    have H := effective_positive_word_relative_perturbation univ X Y hδ
      (fun i _=>hx i) (fun i _=>hy i) (fun i _=>hXY i)
    have hLin := effective_port_factor_bernstein_linear hδ
      (univ : Finset (EffectivePathLifeKey L)).card (by simpa only [card_univ] using hPow)
    simpa only [card_univ] using H.trans
      (mul_le_mul_of_nonneg_right hLin (prod_nonneg fun i _=>hy i))
  · simp [effectiveRightMarkWeight,hO]

theorem effective_proxy_right_probe_integral_rebase {L : ℕ} (k : ℕ)
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (hMark : ∀ᵐ x ∂Measure.pi μ,∀ j,x j∈Icc (0:ℝ) 1)
    (a b : EffectivePathLifeKey L→Measure ℝ)
    [∀ j,IsProbabilityMeasure (a j)] [∀ j,IsProbabilityMeasure (b j)]
    {t δ : ℝ} (ht : t∈Icc (0:ℝ) 1) (hδ : 0≤δ)
    (hRel : ∀ i z,z∈Icc (0:ℝ) 1 →
      |offLifetimeTail (a i) z-offLifetimeTail (b i) z|≤δ*offLifetimeTail (b i) z)
    (hPow : (1+δ)^(Fintype.card (EffectivePathLifeKey L))≤2) :
    let Pa := (Measure.pi μ).prod (Measure.pi a)
    let Pb := (Measure.pi μ).prod (Measure.pi b)
    let E := EffectiveRightProbeEvent k t
    |(Pa E).toReal-(Pb E).toReal|≤
      (2*(Fintype.card (EffectivePathLifeKey L):ℝ)*δ)*(Pb E).toReal := by
  dsimp only
  rw [effective_probe_right_probability_integral k t μ a,
    effective_probe_right_probability_integral k t μ b]
  let M := Measure.pi μ
  let K := 2*(Fintype.card (EffectivePathLifeKey L):ℝ)*δ
  have hI (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] :
      Integrable (effectiveRightMarkWeight ν k t) M := by
    apply (integrable_const (μ:=M) (1:ℝ)).mono'
      (effective_right_mark_weight_measurable ν k t).aestronglyMeasurable
    filter_upwards [] with x
    have H := effective_right_mark_weight_bounds ν k t x
    simpa [Real.norm_eq_abs,abs_of_nonneg H.1] using H.2
  have hPt : ∀ᵐ x ∂M,|effectiveRightMarkWeight a k t x-effectiveRightMarkWeight b k t x|≤
      K*effectiveRightMarkWeight b k t x := by
    filter_upwards [hMark] with x hx
    exact effective_proxy_right_mark_weight_relative k a b x hx ht hδ hRel hPow
  calc
    _ = |∫ x,effectiveRightMarkWeight a k t x-effectiveRightMarkWeight b k t x ∂M| :=
      congrArg abs (integral_sub (hI a) (hI b)).symm
    _ ≤ ∫ x,|effectiveRightMarkWeight a k t x-effectiveRightMarkWeight b k t x| ∂M :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x,K*effectiveRightMarkWeight b k t x ∂M :=
      integral_mono_ae ((hI a).sub (hI b)).abs ((hI b).const_mul K) hPt
    _ = _ := by rw [integral_const_mul]

#print axioms effective_proxy_left_probe_integral_rebase
#print axioms effective_proxy_right_probe_integral_rebase
end
end JSP960.TrueFourCycle
