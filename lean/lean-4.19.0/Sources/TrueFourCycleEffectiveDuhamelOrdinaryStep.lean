module

public import TrueFourCycleEffectiveDuhamelEntryChart
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set intervalIntegral
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def effectiveTwoMarginals (T : EffectiveEucEnd I) (d : ℝ) : Prop :=
  (∀ i, rowAbs (effectiveOperatorMatrix T) i≤d) ∧
  (∀ j, columnAbs (effectiveOperatorMatrix T) j≤d)

omit [Nonempty I] in
theorem effective_tm_neg (T : EffectiveEucEnd I) (d : ℝ) :
    effectiveTwoMarginals (-T) d ↔ effectiveTwoMarginals T d := by
  have h : effectiveOperatorMatrix (-T) = -effectiveOperatorMatrix T := by
    ext i j
    exact (effectiveOpEntryCLM i j).map_neg T
  simp only [effectiveTwoMarginals,h,rowAbs,columnAbs,Matrix.neg_apply,abs_neg]

omit [Nonempty I] in
theorem effective_tm_triple_integral (A R F : ℝ→EffectiveEucEnd I)
    (hA : Continuous A) (hR : Continuous R) (hF : Continuous F)
    {a b p r q : ℝ} (hab : a≤b) (hp : 0≤p) (hr : 0≤r) (hq : 0≤q)
    (ha : ∀ s∈Icc a b, effectiveTwoMarginals (A s) p)
    (hR' : ∀ s∈Icc a b, effectiveTwoMarginals (R s) r)
    (hf : ∀ s∈Icc a b, effectiveTwoMarginals (F s) q) :
    effectiveTwoMarginals (∫ s in a..b, A s*R s*F s) ((b-a)*p*r*q) := by
  let μ := volume.restrict (Ioc a b)
  let X := fun s=>effectiveOperatorMatrix (A s)
  let Y := fun s=>effectiveOperatorMatrix (R s)
  let Z := fun s=>effectiveOperatorMatrix (F s)
  have hProd (s : ℝ) : effectiveOperatorMatrix (A s*R s*F s)=X s*Y s*Z s := by
    simp [X,Y,Z,effective_operator_matrix_mul]
  have hInt (i j : I) : Integrable (fun s=>(X s*Y s*Z s) i j) μ := by
    simp_rw [←hProd]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (((effectiveOpEntryCLM i j).continuous.comp ((hA.mul hR).mul hF)).intervalIntegrable a b)
  have hμ : ∀ᵐ s ∂μ, s ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  have hConst (c : ℝ) : (∫ _ : ℝ,c ∂μ)=(b-a)*c := by
    change (∫ _ : ℝ,c ∂volume.restrict (Ioc a b))=_
    rw [←intervalIntegral.integral_of_le hab,intervalIntegral.integral_const,smul_eq_mul]
  rw [effectiveTwoMarginals,effective_operator_matrix_entry_integral
    (fun s => A s * R s * F s) ((hA.mul hR).mul hF) hab]
  simp_rw [hProd]
  refine ⟨?_,?_⟩
  · intro i
    refine (effective_row_integral_three_factors μ X Y Z hq hr (fun _=>p)
      (integrable_const _) i (hInt i) ?_).trans_eq ?_
    · filter_upwards [hμ] with s hs
      have h := Ioc_subset_Icc_self hs
      exact ⟨(hf s h).1,(hR' s h).1,(ha s h).1 i⟩
    · rw [hConst]; ring
  · intro j
    refine (effective_column_integral_three_factors μ X Y Z hp hr (fun _=>q)
      (integrable_const _) j (fun i=>hInt i j) ?_).trans_eq ?_
    · filter_upwards [hμ] with s hs
      have h := Ioc_subset_Icc_self hs
      exact ⟨(ha s h).2,(hR' s h).2,(hf s h).2 j⟩
    · rw [hConst]; ring

theorem effective_duhamel_ordinary_step
    (right : Bool) (R f : ℝ→EffectiveEucEnd I) (hR : Continuous R) (hf : Continuous f)
    {a b r B : ℝ} (hab : a≤b) (hr : 0≤r) (hB : 0≤B)
    (hR' : ∀ s∈Icc a b, effectiveTwoMarginals (R s) r)
    (hf' : ∀ s∈Icc a b, effectiveTwoMarginals (f s) B) :
    effectiveTwoMarginals (effectiveDuhamelKernel right
      (effectiveMatrixCLM (flatLinkMatrix : Matrix I I ℝ)) R f a b) (2*(b-a)*r*B) := by
  let K := effectiveFlatBackward (effectiveMatrixCLM (flatLinkMatrix : Matrix I I ℝ)) b
  have hK : Continuous K :=
    continuous_const.add ((((Real.continuous_exp.comp (continuous_id.sub continuous_const)).sub
      continuous_const)).smul continuous_const)
  have hK' (s : ℝ) (hs : s∈Icc a b) : effectiveTwoMarginals (K s) 2 := by
    unfold effectiveTwoMarginals
    rw [effective_operator_matrix_flat]
    exact ⟨effective_flat_matrix_row_bound hs.2, effective_flat_matrix_column_bound hs.2⟩
  unfold effectiveDuhamelKernel
  rw [effective_tm_neg]
  cases right
  · change effectiveTwoMarginals (∫ s in a..b, K s * R s * f s) (2 * (b-a) * r * B)
    rw [show 2 * (b-a) * r * B = (b-a) * 2 * r * B by ring]
    exact effective_tm_triple_integral K R f hK hR hf hab
      (by norm_num) hr hB hK' hR' hf'
  · change effectiveTwoMarginals (∫ s in a..b, f s * R s * K s) (2 * (b-a) * r * B)
    rw [show 2 * (b-a) * r * B = (b-a) * B * r * 2 by ring]
    exact effective_tm_triple_integral f R K hf hR hK hab
      hB hr (by norm_num) hf' hR' hK'

#print axioms effective_duhamel_ordinary_step
end
end JSP960.TrueFourCycle
