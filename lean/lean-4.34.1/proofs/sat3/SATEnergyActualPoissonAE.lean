module

public import SATEnergyActualPoissonBackground
@[expose] public section

/-! The conditional reports are only unique almost surely. The true
Poisson last-slot bound uses layerwise almost-sure comparison under
each actual product report law, with no hypotheses on null point
versions of the physical kernels. -/
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Filter Finset Response.SATModel
namespace Response.SATModel.EnergyBridge
section Last
variable {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (f : ∀ k, A × (Fin k → A) → ℝ) (g p : ∀ k, (Fin k → A) → ℝ)
theorem actual_poisson_last_clause_ae
    {rate G P R : ℝ} (hr : 0 ≤ rate)
    (hg : ∀ k, Integrable (g k) (piReport ν k))
    (hp : ∀ k, Integrable (p k) (piReport ν k))
    (hf : ∀ n, Integrable (f n) (ν.prod (piReport ν n)))
    (cover : ∀ k,∀ᵐ a ∂piReport ν k, g k a ≤ p k a + conditionalListMark f k a)
    (hG : HasSum (fun k => poissonWeight rate k * ∫ a,g k a ∂piReport ν k) G)
    (hP : HasSum (fun k => poissonWeight rate k * ∫ a,p k a ∂piReport ν k) P)
    (hR : HasSum (fun k => poissonWeight rate k * markedMeasuredMean ν f k) R) :
    G ≤ P+rate*R := by
  have hT := poisson_real_mark ν f rate hf hR
  rw [← hG.tsum_eq, ← (hP.add hT).tsum_eq]
  apply hG.summable.tsum_le_tsum _ (hP.add hT).summable
  intro k
  rw [← mul_add,← integral_conditionalListMark ν f k,
    ← integral_add (hp k) (integrable_conditionalListMark ν f k hf)]
  exact mul_le_mul_of_nonneg_left
    (integral_mono_ae (hg k) ((hp k).add (integrable_conditionalListMark ν f k hf)) (cover k))
    (poisson_nonneg hr k)


end Last
section State
variable {A E : Type*} {Ω : Type} [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure A) [IsProbabilityMeasure ν] (η : Measure E) [IsProbabilityMeasure η]
private theorem integralBound {f : E → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ e, f e ∈ Set.Icc 0 M) : Integrable f η :=
  (integrable_const M).mono' hf.aestronglyMeasurable (Eventually.of_forall (fun e => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb e).1]
    exact (hb e).2))

theorem actual_poisson_state_cover_ae
    (off : ∀ k, ((Fin k → A) × E) → Ω) (hOff : ∀ k, Measurable (off k))
    (g p : Ω → ℝ) (F : Ω × A → ℝ) (hg : Measurable g) (hp : Measurable p) (hF : Measurable F)
    {Mg Mp MF : ℝ} (hBg : ∀ s, g s ∈ Set.Icc 0 Mg)
    (hBp : ∀ s, p s ∈ Set.Icc 0 Mp) (hBF : ∀ z, F z ∈ Set.Icc 0 MF)
    {rate : ℝ} (hr : 0 ≤ rate)
    (cover : ∀ k, ∀ᵐ x ∂(piReport ν k).prod η, g (off k x) ≤ p (off k x) +
      conditionalListMark (fun j z => F (off j (z.2,x.2),z.1)) k x.1) :
    let P := (Response.SAT.poissonMix rate (remainingLaw ν η off)).toMeasure
    (∫ s,g s ∂P) ≤ (∫ s,p s ∂P) + rate*(∫ s,∫ a,F (s,a) ∂ν ∂P) := by
  have hpoint (k : ℕ) : ∀ᵐ a ∂piReport ν k,
      rootFromList η off g k a ≤ rootFromList η off p k a+
        conditionalListMark (measuredSlotKernel η off F) k a := by
    filter_upwards [Measure.ae_ae_of_ae_prod (cover k)] with a ha
    have im : Measurable (fun e => off k (a,e)) := (hOff k).comp (measurable_const.prodMk measurable_id)
    have iG : Integrable (fun e => g (off k (a,e))) η := integralBound η (hg.comp im) (fun e => hBg (off k (a,e)))
    have iP : Integrable (fun e => p (off k (a,e))) η := integralBound η (hp.comp im) (fun e => hBp (off k (a,e)))
    have hm : Integrable (fun e => conditionalListMark (fun j z => F (off j (z.2,e),z.1)) k a) η := by
      cases k with
      | zero => exact integrable_const 0
      | succ j =>
        exact integrable_finsetSum _ (fun i _ => integralBound η
          (hF.comp (((hOff j).comp (measurable_const.prodMk measurable_id)).prodMk measurable_const))
          (fun _ => hBF _))
    have heq : (∫ e, conditionalListMark (fun j z => F (off j (z.2,e),z.1)) k a ∂η) =
        conditionalListMark (measuredSlotKernel η off F) k a := by
      cases k with
      | zero => simp [conditionalListMark]
      | succ j =>
        change (∫ e,∑ i : Fin (j+1),F (off j (Fin.removeNth i a,e),a i) ∂η) = _
        have iM (i : Fin (j+1)) : Integrable (fun e => F (off j (Fin.removeNth i a,e),a i)) η :=
          integralBound η (hF.comp (((hOff j).comp (measurable_const.prodMk measurable_id)).prodMk measurable_const))
            (fun _ => hBF _)
        exact integral_finsetSum _ (fun i _ => iM i)
    unfold rootFromList
    rw [← heq,← integral_add iP hm]
    exact integral_mono_ae iG (iP.add hm) ha
  exact actual_poisson_last_clause_ae ν (measuredSlotKernel η off F) (rootFromList η off g) (rootFromList η off p)
    hr (rootFromList_integrable ν η off hOff g hg hBg) (rootFromList_integrable ν η off hOff p hp hBp)
    (integrable_slot_kernel ν η off hOff F hF hBF) hpoint
    (rootFromList_sum ν η off hOff g hg hBg hr) (rootFromList_sum ν η off hOff p hp hBp hr)
    (mark_removed_poisson_law ν η off hOff F hF hBF hr)


end State
namespace NorthRoundState
section Abstract
variable {Ω : Type} [MeasurableSpace Ω] (T : NorthRoundState Ω)
    (G : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {E : Type*} [MeasurableSpace E] (η : Measure E) [IsProbabilityMeasure η]

theorem actual_AV_request_from_poisson_cover_ae
    (hG : Measurable G) (hg : ∀ s, G s ∈ Set.Icc 0 (T.C s))
    {δ : ℝ} (hδ : 0 ≤ δ) (cal : T.Calibrated μ)
    (off : ∀ k, ((Fin k → Ω × Ω) × E) → Ω) (hOff : ∀ k, Measurable (off k))
    (hμ : (Response.SAT.poissonMix Boundary.rate (remainingLaw (μ.prod μ) η off)).toMeasure = μ)
    (cover : ∀ k,∀ᵐ x ∂(piReport (μ.prod μ) k).prod η,
      T.witness (off k x)*G (off k x) ≤
        (δ/2)*(T.witness (off k x)*T.C (off k x))+
        conditionalListMark (fun j z => T.twoMarks G (off j (z.2,x.2),z.1)) k x.1) :
    (∫ s,G s ∂μ) ≤ δ/(2*(1-(97/100:ℝ))) := by
  have hp₀ : 0 ≤ δ/2 := div_nonneg hδ (by norm_num)
  have hP (s : Ω) : (δ/2)*(T.witness s*T.C s) ∈ Set.Icc 0 (δ/2) := by
    have h := T.witness_times_request (G := T.C) (fun y => ⟨(T.C_range y).1,le_rfl⟩) s
    exact ⟨mul_nonneg hp₀ h.1,mul_le_of_le_one_right hp₀ h.2⟩
  have he := actual_poisson_state_cover_ae (μ.prod μ) η off hOff
    (fun s => T.witness s*G s) (fun s => (δ/2)*(T.witness s*T.C s)) (T.twoMarks G)
    (T.measWitness.mul hG) (measurable_const.mul (T.measWitness.mul T.measC)) (T.measurable_twoMarks G hG)
    (T.witness_times_request hg) hP (T.twoMarks_range G hg) Boundary.rate_pos.le cover
  dsimp only at he
  rw [hμ,integral_const_mul,T.integrated_twoMarks G μ hG hg] at he
  exact T.actual_AV_request_bound μ cal hG hg hδ he


end Abstract
theorem physicalBare_AV_request_from_local_cover_ae (T : NorthRoundState WholeHalf)
    (G : WholeHalf → ℝ) (hG : Measurable G) (hg : ∀ p,G p ∈ Set.Icc 0 (T.C p))
    {δ : ℝ} (hδ : 0 ≤ δ) (cal : T.Calibrated wholeBareLaw)
    (cover : ∀ k,∀ᵐ x ∂(piReport wholeChildPrior.toMeasure k).prod wholeStarArm.toMeasure,
      T.witness (reconstructBareOpp k x)*G (reconstructBareOpp k x) ≤
        (δ/2)*(T.witness (reconstructBareOpp k x)*T.C (reconstructBareOpp k x))+
        conditionalListMark (fun j z => T.twoMarks G (reconstructBareOpp j (z.2,x.2),z.1)) k x.1) :
    (∫ s,G s ∂wholeBareLaw) ≤ δ/(2*(1-(97/100:ℝ))) :=
  T.actual_AV_request_from_poisson_cover_ae G wholeBareLaw wholeStarArm.toMeasure hG hg hδ cal
    reconstructBareOpp reconstructBareOpp_measurable wholeBare_reconstructed_Poisson cover

end NorthRoundState
#print axioms actual_poisson_state_cover_ae
#print axioms NorthRoundState.physicalBare_AV_request_from_local_cover_ae
end Response.SATModel.EnergyBridge
