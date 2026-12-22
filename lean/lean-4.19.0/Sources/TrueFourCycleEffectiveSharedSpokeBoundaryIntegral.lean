module

public import TrueFourCycleEffectiveSharedSpokeBoundary
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def effectiveRightEmptySpokeCenter {p : ℕ}
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) (t s a : ℝ) : ℝ :=
  if a<t then
    effectivePathSpokeCov (ν (.inl (Fin.last (p+1)))) a s *
      offLifetimeTail (ν (.inr (Fin.last p))) a
  else 0

theorem effective_empty_right_spoke_integrand_packed {p : ℕ}
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ) (m : Fin (p+1)→ℝ) :
    let h : (p+1)+0=p+1 := Nat.add_zero _
    let w := effectiveLastClockData p m
    effectiveVertexMeetingMarkKernel h ν t s m =
      effectiveRightEmptySpokeCenter ν t s w.2 * effectiveSpokeLeftArm ν t w.2 w.1 := by
  dsimp only
  rw [effective_shared_spoke_right_empty_integrand (by omega)]
  simp only [Nat.add_sub_cancel,show (⟨p,by omega⟩ : Fin (p+1))=Fin.last p from rfl]
  let w := effectiveLastClockData p m
  let a := w.2
  let x := w.1
  change _ = effectiveRightEmptySpokeCenter ν t s a * effectiveSpokeLeftArm ν t a x
  have ha : a=m (Fin.last p) := effective_last_clock_data_value p m
  have hx (i : Fin (p+1)) (hi : i.val<p) : effectiveCompleteMarkPrefix x i=m i := by
    rw [effectiveCompleteMarkPrefix,dite_eq_left hi]
    exact effective_last_clock_data_left p m ⟨i.val,hi⟩
  have ho := effective_window_prefix_congr _ _ hx a t
  have hd := effective_left_deadline_prefix_congr _ _ hx t
  simp only [←ha,effectiveRightEmptySpokeCenter,effectiveSpokeLeftArm,ho,hd]
  by_cases hT : a<t <;> by_cases hO : EffectiveOrderedMarkWindow m p a t <;>
    simp [hT,hO]

theorem effective_empty_right_spoke_conditional_integral {p : ℕ}
    (μ : Fin (p+1)→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ) :
    let h : (p+1)+0=p+1 := Nat.add_zero _
    (∫ z,effectiveVertexMeetingMarkKernel h ν t s z ∂Measure.pi μ) =
      ∫ a,effectiveRightEmptySpokeCenter ν t s a *
        (∫ x,effectiveSpokeLeftArm ν t a x ∂Measure.pi (fun i : Fin p=>μ (effectiveLastClockIndex p (.inl i))))
        ∂μ (Fin.last p) := by
  dsimp only
  let X := Measure.pi (fun i : Fin p=>μ (effectiveLastClockIndex p (.inl i)))
  let e := effectiveLastClockData p
  let f := fun a (x : Fin p→ℝ)=>effectiveSpokeLeftArm ν t a x
  let c := effectiveRightEmptySpokeCenter ν t s
  let K := fun w : (Fin p→ℝ)×ℝ=>c w.2*f w.2 w.1
  have hK : effectiveVertexMeetingMarkKernel (Nat.add_zero (p+1)) ν t s=K ∘ e :=
    funext (effective_empty_right_spoke_integrand_packed ν t s)
  have hPres := effective_last_clock_data_preserves p μ
  have hg := effective_spoke_kernel_integrable (Nat.add_zero (p+1)) μ ν t s
  rw [hK] at hg
  have hInt : Integrable K (X.prod (μ (Fin.last p))) :=
    (hPres.integrable_comp_emb e.measurableEmbedding).mp hg
  rw [hK]
  change (∫ w,K (e w) ∂Measure.pi μ)=_
  rw [hPres.integral_comp' K,integral_prod_symm _ hInt]
  simp only [K,integral_const_mul,f,c,X]

#print axioms effective_empty_right_spoke_conditional_integral
end
end JSP960.TrueFourCycle
