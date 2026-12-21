module

public import TrueFourCycleDirectNativeCenter
public import TrueFourCycleIndependentOffSameMBridge
@[expose] public section

/-! Draft q_H-specific adapter. Uniform-in-center literal product debt
means no actual-terminal-density replacement is needed here. -/
namespace JSP960.TrueFourCycle
open Filter Finset MeasureTheory Set JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.Catalog
open scoped BigOperators Topology Classical Matrix
noncomputable section

/-- Exact oriented four-label carrier, no cyclic quotient on either side. -/
abbrev DirectCycleTuple (n : ℕ) :=
  {x : Fin n × Fin n × Fin n × Fin n //
    distinctCycle x.1 x.2.1 x.2.2.1 x.2.2.2}

def directLabelsToCycleTuple {n : ℕ} (v : DirectFourLabels n) : DirectCycleTuple n :=
  ⟨(v.val 0,v.val 1,v.val 2,v.val 3),
    ⟨fun h=>(by decide : (0:Fin 4)≠1) (v.property h),
     fun h=>(by decide : (0:Fin 4)≠2) (v.property h),
     fun h=>(by decide : (0:Fin 4)≠3) (v.property h),
     fun h=>(by decide : (1:Fin 4)≠2) (v.property h),
     fun h=>(by decide : (1:Fin 4)≠3) (v.property h),
     fun h=>(by decide : (2:Fin 4)≠3) (v.property h)⟩⟩

def cycleTupleToDirectLabels {n : ℕ} (v : DirectCycleTuple n) : DirectFourLabels n := by
  let x := v.val
  refine ⟨![x.1,x.2.1,x.2.2.1,x.2.2.2],?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := v.property
  intro i j e
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val_zero,Matrix.cons_val_succ] at e <;>
    first | rfl | (exfalso; exact h₁ e) | (exfalso; exact h₁ e.symm) |
      (exfalso; exact h₂ e) | (exfalso; exact h₂ e.symm) |
      (exfalso; exact h₃ e) | (exfalso; exact h₃ e.symm) |
      (exfalso; exact h₄ e) | (exfalso; exact h₄ e.symm) |
      (exfalso; exact h₅ e) | (exfalso; exact h₅ e.symm) |
      (exfalso; exact h₆ e) | (exfalso; exact h₆ e.symm)

def directCycleTupleEquiv (n : ℕ) : DirectFourLabels n ≃ DirectCycleTuple n where
  toFun := directLabelsToCycleTuple
  invFun := cycleTupleToDirectLabels
  left_inv v := by
    apply Subtype.ext; funext i; fin_cases i <;> rfl
  right_inv x := by
    apply Subtype.ext; rfl

theorem direct_label_sum_equiv_cycle_tuple (n : ℕ) (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ v : DirectFourLabels n, f (v.val 0) (v.val 1) (v.val 2) (v.val 3)) =
      ∑ x : DirectCycleTuple n, f x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2 := by
  exact Equiv.sum_comp (directCycleTupleEquiv n)
    (fun x=>f x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2)

theorem direct_label_sum_eq_cycleFold (n : ℕ) (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ v : DirectFourLabels n, f (v.val 0) (v.val 1) (v.val 2) (v.val 3)) = cycleFold f := by
  classical
  rw [direct_label_sum_equiv_cycle_tuple]
  let p (x : Fin n × Fin n × Fin n × Fin n) :=
    distinctCycle x.1 x.2.1 x.2.2.1 x.2.2.2
  let F (x : Fin n × Fin n × Fin n × Fin n) := f x.1 x.2.1 x.2.2.1 x.2.2.2
  have h : (∑ x : DirectCycleTuple n,F x.val) =
      ∑ x ∈ Finset.univ.filter p,F x :=
    (Finset.sum_subtype _ (fun x=>by simp [p]) F).symm
  change (∑ x : DirectCycleTuple n,F x.val)=_
  rw [h,Finset.sum_filter]
  simp only [Fintype.sum_prod_type,p,F,cycleFold]

theorem suffix_filtered_singleton_clock_rank
    (T : Finset Offer) (g : Graph) (keep : Offer → Bool) (e : Edge) :
    let lab := c4SuffixLabel T g
    let d := Fintype.card (OfferType (suffixCatalog T g))
    (∫ x : Fin d → ℝ, bit (decide (e∈(scan g
        ((c4PhaseOrder (fun i=> (lab i).val) x).filter keep)).1))
      ∂(PriorityClockLaw.clockMeasure clockMeasure)) =
      mean (suffixLaw T g) (fun r=>bit (decide (e∈(scan g ((rankList r).filter keep)).1))) := by
  intro lab d
  apply integral_priority_with_label lab
  intro r x hx
  rw [phase_order_on_priority_chamber (fun i=>(lab i).val) x r hx]
  rfl

theorem native_direct_debt_actual_prefix_center_small
    (C eps : ℝ) (hC : 0≤C) (heps : 0<eps)
    (hCenter : Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (nativePrefixMeanDensity n (host (physicalCompleteGraph n) w) ∉
        Set.Icc 0 (nativeDirectDensityEnvelope C n)))) atTop (𝓝 0)) :
    Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (eps*(n:ℝ)^(3/2:ℝ)<
        nativeDirectLiteralProductDebt n (nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)) w)))
      atTop (𝓝 0) := by
  have hU := original_jsp960_late_independent_debt_o_n32 C eps hC heps
  have hSum := hU.add hCenter
  rw [add_zero] at hSum
  apply squeeze_zero' (Eventually.of_forall (fun n=>by
    unfold prob
    exact sum_nonneg fun w hw=>mul_nonneg ((prefixLaw _ _ _).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num))) _ hSum
  apply Eventually.of_forall
  intro n
  unfold prob
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro w hw
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ ((prefixLaw _ _ _).weight_nonneg w hw)
  let p := nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)
  let X := eps*(n:ℝ)^(3/2:ℝ)
  change bit (decide (X<nativeDirectLiteralProductDebt n p w)) ≤
    bit (decide (∃ q∈Set.Icc 0 (nativeDirectDensityEnvelope C n),
      X<nativeDirectLiteralProductDebt n q w))+
    bit (decide (p∉Set.Icc 0 (nativeDirectDensityEnvelope C n)))
  by_cases hp : p∈Set.Icc 0 (nativeDirectDensityEnvelope C n)
  · by_cases hD : X<nativeDirectLiteralProductDebt n p w
    · have hs : ∃ q∈Set.Icc 0 (nativeDirectDensityEnvelope C n),
          X<nativeDirectLiteralProductDebt n q w := ⟨p,hp,hD⟩
      have hh : (∃ q, (0≤q ∧ q≤nativeDirectDensityEnvelope C n) ∧
          X<nativeDirectLiteralProductDebt n q w) := hs
      simp [bit,hp,hD,hh]
    · simp [bit,hp,hD]; split <;> norm_num
  · simp [bit,hp]; split <;> split <;> norm_num

#print axioms suffix_filtered_singleton_clock_rank
#print axioms native_direct_debt_actual_prefix_center_small
end
end JSP960.TrueFourCycle
