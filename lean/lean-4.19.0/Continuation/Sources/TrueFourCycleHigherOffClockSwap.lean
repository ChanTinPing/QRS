module

public import BookSingleSurvivalContinuous
public import TrueFourCycleConditionalParts
@[expose] public section

/-! Draft: reusable continuous-clock swap of the higher/opposite OFF
term. A mask of physical coordinates is fixed by the chosen slice.
Discrete rank tapes are not independently permuted coordinatewise. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set Filter JSP960.BookSingleSurvival.Continuous
open scoped BigOperators Classical
noncomputable section

def higherOffReadKeySwap {W K : Type*} [DecidableEq W] [DecidableEq K]
    (a b : W) (J : Finset K) : Equiv.Perm (W×K) where
  toFun z := if z.2∈J then (Equiv.swap a b z.1,z.2) else z
  invFun z := if z.2∈J then (Equiv.swap a b z.1,z.2) else z
  left_inv z := by rcases z with ⟨w,k⟩; by_cases h : k∈J <;> simp [h]
  right_inv z := by rcases z with ⟨w,k⟩; by_cases h : k∈J <;> simp [h]

theorem higher_off_read_key_swap_involutive {W K : Type*} [DecidableEq W] [DecidableEq K]
    (a b : W) (J : Finset K) :
    Function.Involutive (higherOffReadKeySwap a b J) := by
  intro z
  exact (higherOffReadKeySwap a b J).left_inv z

/-- The selector is the least isolated root and its union of read keys.
It remains the same after swapping. On the bad region the selection can
be the identity. The same continuous product tape measure is preserved. -/
theorem higher_off_adaptive_clock_swap_cancels_low
    {I : Type*} [Fintype I] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (plan : (I→ℝ) → Equiv.Perm I) (G : Set (I→ℝ)) (f : (I→ℝ) → ℝ)
    (hMeas : ∀ e, MeasurableSet {x | plan x=e})
    (hInv : ∀ x, Function.Involutive (plan x))
    (hStable : ∀ x, plan (readPerm (plan x) x)=plan x)
    (hGood : ∀ x, readPerm (plan x) x∈G ↔ x∈G)
    (hSigned : ∀ x∈G, f (readPerm (plan x) x)= -f x) :
    (∫ x,G.indicator f x ∂(Measure.pi (fun _ : I=>μ)))=0 := by
  let p (x : I→ℝ) := readPerm (plan x) x
  have hp : Function.Involutive p := by
    intro x
    funext i
    simp only [p,readPerm_apply,hStable]
    exact congrArg x (hInv x i)
  let E := hp.toPerm p
  have hP : MeasurePreserving E (Measure.pi (fun _ : I=>μ)) (Measure.pi (fun _ : I=>μ)) :=
    piecewise_perm_preserves μ E plan (fun x i=>readPerm_apply (plan x) x i) hMeas
  let F : (I→ℝ) ≃ᵐ (I→ℝ) :=
    { toEquiv := E
      measurable_toFun := hP.measurable
      measurable_invFun := hP.measurable }
  have hChange := hP.integral_comp F.measurableEmbedding (G.indicator f)
  have hNeg (x : I→ℝ) : G.indicator f (E x)= -G.indicator f x := by
    change G.indicator f (readPerm (plan x) x) = _
    by_cases hx : x∈G
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem ((hGood x).mpr hx),hSigned x hx]
    · rw [Set.indicator_of_not_mem hx,Set.indicator_of_not_mem (fun h=>hx ((hGood x).mp h)),neg_zero]
  change (∫ x,G.indicator f (E x) ∂(Measure.pi (fun _ : I=>μ))) = _ at hChange
  simp_rw [hNeg,integral_neg] at hChange
  linarith only [hChange]

theorem higher_off_absolute_integral_after_low_swap
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (G : Set X) (hG : MeasurableSet G) (f : X → ℝ)
    (hI : Integrable f μ) (hBound : ∀ x, |f x|≤1)
    (hZero : (∫ x,G.indicator f x ∂μ)=0) :
    |∫ x,f x ∂μ|≤(μ Gᶜ).toReal := by
  have hEq (x : X) : f x=G.indicator f x+Gᶜ.indicator f x := by
    by_cases h : x∈G <;> simp [h,Set.indicator_of_mem,Set.indicator_of_not_mem]
  have hOnly : (∫ x,f x ∂μ)=(∫ x,Gᶜ.indicator f x ∂μ) := by
    calc
      _ = ∫ x,G.indicator f x+Gᶜ.indicator f x ∂μ :=
        integral_congr_ae (Eventually.of_forall hEq)
      _ = _ := by rw [integral_add (hI.indicator hG) (hI.indicator hG.compl),hZero,zero_add]
  rw [hOnly]
  refine abs_integral_le_integral_abs.trans ?_
  have hB := integral_mono (hI.indicator hG.compl).abs
    ((integrable_const (1:ℝ)).indicator hG.compl) (fun x=>by
      by_cases hx : x∈Gᶜ
      · simpa [Set.indicator_of_mem hx] using hBound x
      · simp [Set.indicator_of_not_mem hx])
  refine hB.trans_eq ?_
  rw [integral_indicator hG.compl,integral_const]
  simp [Measure.real,Measure.restrict_apply_univ]

#print axioms higher_off_adaptive_clock_swap_cancels_low
#print axioms higher_off_absolute_integral_after_low_swap
end
end JSP960.TrueFourCycle
