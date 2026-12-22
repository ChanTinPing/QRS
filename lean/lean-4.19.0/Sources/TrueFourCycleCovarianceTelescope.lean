module

public import TrueFourCycleThreeRootPivot
@[expose] public section

/-! Two-root covariance as a sum over genuine physical-coordinate
pivots. The three-root polarization in the next file keeps its passive
query in the correct clock array. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Filter Set
open scoped BigOperators
noncomputable section

def falseTape (d : ℕ) : {k : Fin d × Bool // k.2 = false} ≃ Fin d where
  toFun k := k.val.1
  invFun k := ⟨(k,false),rfl⟩
  left_inv k := Subtype.ext (Prod.ext rfl k.prop.symm)
  right_inv _ := rfl

def trueTape (d : ℕ) : {k : Fin d × Bool // ¬k.2 = false} ≃ Fin d where
  toFun k := k.val.1
  invFun k := ⟨(k,true),by simp⟩
  left_inv k := Subtype.ext (Prod.ext rfl (Bool.eq_true_of_not_eq_false k.prop).symm)
  right_inv _ := rfl

def splitTwoTape (d : ℕ) : RawTwoTape d ≃ᵐ ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d × Bool => ℝ)
    (fun k => k.2 = false)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) (falseTape d)).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) (trueTape d)))

theorem splitTwoTape_apply (d : ℕ) (x : RawTwoTape d) :
    splitTwoTape d x = (hybrid x d,hybrid x 0) := by
  change (fun i => x (i,false),fun i => x (i,true)) = _
  apply Prod.ext
  · funext i
    simp [hybrid,i.isLt]
  · funext i
    simp [hybrid]

theorem measurePreserving_splitTwoTape (μ : Measure ℝ) [IsProbabilityMeasure μ] (d : ℕ) :
    MeasurePreserving (splitTwoTape d) (PriorityClockLaw.clockMeasure μ)
      ((PriorityClockLaw.clockMeasure μ : Measure (Fin d → ℝ)).prod (PriorityClockLaw.clockMeasure μ)) :=
  ((measurePreserving_piCongrLeft (fun _ : Fin d => μ) (falseTape d)).prod
    (measurePreserving_piCongrLeft (fun _ : Fin d => μ) (trueTape d))).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin d × Bool => μ) (fun k => k.2 = false))

def rootMean {d : ℕ} (μ : Measure ℝ) (F : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x, F x ∂(PriorityClockLaw.clockMeasure μ)

def rootCov {d : ℕ} (μ : Measure ℝ) (F G : (Fin d → ℝ) → ℝ) : ℝ :=
  rootMean μ (fun x => F x*G x) - rootMean μ F * rootMean μ G

theorem rootMean_as_twoTape (d : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : (Fin d → ℝ) → ℝ) :
    rootMean μ F = ∫ x, F (hybrid x d) ∂(PriorityClockLaw.clockMeasure μ) := by
  have h := (measurePreserving_splitTwoTape μ d).integral_comp
    (splitTwoTape d).measurableEmbedding (fun z => F z.1 * (1:ℝ))
  let : IsProbabilityMeasure (PriorityClockLaw.clockMeasure (I:=Fin d) μ) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  rw [integral_prod_mul F (fun _ : Fin d → ℝ => (1:ℝ))] at h
  have h₁ : (∫ _ : Fin d → ℝ, (1:ℝ) ∂(PriorityClockLaw.clockMeasure μ)) = 1 := by simp
  rw [h₁,mul_one] at h
  simpa only [splitTwoTape_apply,mul_one,rootMean] using h.symm

theorem mean_product_decoupled (d : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F G : (Fin d → ℝ) → ℝ) :
    rootMean μ F * rootMean μ G =
      ∫ x, F (hybrid x d) * G (hybrid x 0) ∂(PriorityClockLaw.clockMeasure μ) := by
  have h := (measurePreserving_splitTwoTape μ d).integral_comp
    (splitTwoTape d).measurableEmbedding (fun z => F z.1 * G z.2)
  let : IsProbabilityMeasure (PriorityClockLaw.clockMeasure (I:=Fin d) μ) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  rw [integral_prod_mul F G] at h
  simpa only [splitTwoTape_apply,rootMean] using h.symm

theorem integrate_bounded_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {F : Ω → ℝ} (hF : Measurable F)
    (B : ℝ) (hB : ∀ x, |F x| ≤ B) : Integrable F μ := by
  apply Integrable.mono' (integrable_const B) hF.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x

theorem pivotDiff_bound {d : ℕ} {G : (Fin d → ℝ) → ℝ}
    {A : ℝ} (hG : ∀ x, |G x| ≤ A) (i : Fin d) (x : RawTwoTape d) :
    |pivotDiff i G x| ≤ 2*A := by
  unfold pivotDiff
  exact (abs_sub _ _).trans (by linarith [hG (hybrid x (i.val+1)),hG (hybrid x i.val)])

theorem leftDiff_bound {d : ℕ} {F : (Fin d → ℝ) → ℝ}
    {A : ℝ} (hF : ∀ x, |F x| ≤ A) (i : Fin d) (x : RawTwoTape d) :
    |leftDiff i F x| ≤ 2*A := by
  unfold leftDiff
  exact (abs_sub _ _).trans (by linarith [hF (hybrid x d),hF (hybrid (pointSwap i x) d)])

theorem sum_pivotDiff {d : ℕ} (G : (Fin d → ℝ) → ℝ) (x : RawTwoTape d) :
    ∑ i : Fin d, pivotDiff i G x = G (hybrid x d) - G (hybrid x 0) := by
  unfold pivotDiff
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => G (hybrid x (i+1)) - G (hybrid x i))]
  exact Finset.sum_range_sub (fun i => G (hybrid x i)) d

/-- Finite replica covariance identity with the original raw address
order, not a conditional independence assertion about the queries. -/
theorem rootCov_eq_pivots {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F G : (Fin d → ℝ) → ℝ) (hF : Measurable F) (hG : Measurable G)
    {A B : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x, |F x| ≤ A) (hg : ∀ x, |G x| ≤ B) :
    rootCov μ F G = (1/2:ℝ) * ∑ i : Fin d,
       ∫ x, leftDiff i F x * pivotDiff i G x ∂(PriorityClockLaw.clockMeasure μ) := by
  let ν : Measure (RawTwoTape d) := PriorityClockLaw.clockMeasure μ
  let : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  have hP (j : ℕ) : Integrable (fun x => F (hybrid x d)*G (hybrid x j)) ν := by
    apply integrate_bounded_real ν
      ((hF.comp (hybrid_measurable d)).mul (hG.comp (hybrid_measurable j))) (A*B)
    intro x
    simp only [Pi.mul_apply,Function.comp_apply,abs_mul]
    exact mul_le_mul (hf _) (hg _) (abs_nonneg _) hA
  have hD (i : Fin d) : Integrable (fun x => F (hybrid x d) * pivotDiff i G x) ν := by
    apply integrate_bounded_real ν
      ((hF.comp (hybrid_measurable d)).mul (pivotDiff_measurable i hG)) (A*(2*B))
    intro x
    simp only [Pi.mul_apply,Function.comp_apply,abs_mul]
    exact mul_le_mul (hf _) (pivotDiff_bound hg _ _) (abs_nonneg _) hA
  unfold rootCov
  rw [rootMean_as_twoTape d μ (fun x => F x*G x),mean_product_decoupled d μ F G,
    ← integral_sub (hP d) (hP 0)]
  have he (x : RawTwoTape d) :
      F (hybrid x d)*G (hybrid x d) - F (hybrid x d)*G (hybrid x 0) =
        ∑ i : Fin d, F (hybrid x d)*pivotDiff i G x := by
    rw [← Finset.mul_sum,sum_pivotDiff,mul_sub]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hD i)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact pivot_polarization μ i F G (hD i)

end
end JSP960.TrueFourCycle
