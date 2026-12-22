module

public import TrueFourCycleEffectiveSharedSpokeBoundaryIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def effectiveReverseClockData (L : ℕ) : (Fin L→ℝ) ≃ᵐ (Fin L→ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _=>ℝ) Fin.revPerm

theorem effective_reverse_clock_value {L : ℕ} (x : Fin L→ℝ) (i : Fin L) :
    effectiveReverseClockData L x i=x i.rev := by
  have hh : Fin.revPerm (i.rev) = i := Fin.rev_rev i
  rw [←hh]
  change MeasurableEquiv.piCongrLeft (fun _ : Fin L=>ℝ) Fin.revPerm x
    (Fin.revPerm i.rev)=x ((Fin.revPerm i.rev).rev)
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  simp

theorem effective_reverse_clock_preserves {L : ℕ}
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (effectiveReverseClockData L) (Measure.pi μ) (Measure.pi fun i=>μ i.rev) := by
  have h := measurePreserving_piCongrLeft (fun i : Fin L=>μ i.rev) Fin.revPerm
  have hh (i : Fin L) : (Fin.revPerm i).rev=i := Fin.rev_rev i
  simpa only [effectiveReverseClockData,hh] using h

def effectiveLeftEmptySpokeCenter {p : ℕ}
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) (t s b : ℝ) : ℝ :=
  if b<s then
    effectivePathSpokeCov (ν (.inl 0)) t b * offLifetimeTail (ν (.inr 0)) b
  else 0

theorem effective_empty_left_spoke_integrand_packed {p : ℕ}
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ) (m : Fin (p+1)→ℝ) :
    let h : 0+(p+1)=p+1 := Nat.zero_add _
    let w := effectiveLastClockData p (effectiveReverseClockData (p+1) m)
    effectiveVertexMeetingMarkKernel h ν t s m =
      effectiveLeftEmptySpokeCenter ν t s w.2 * effectiveSpokeRightArm ν s w.2 w.1 := by
  dsimp only
  rw [effective_shared_spoke_left_empty_integrand (by omega)]
  simp only [Nat.add_sub_cancel,show (⟨0,by omega⟩ : Fin (p+1))=0 from rfl]
  let w := effectiveLastClockData p (effectiveReverseClockData (p+1) m)
  let b := w.2
  let y := w.1
  change _ = effectiveLeftEmptySpokeCenter ν t s b * effectiveSpokeRightArm ν s b y
  have hb : b=m 0 := by
    change (effectiveLastClockData p (effectiveReverseClockData (p+1) m)).2 = _
    rw [effective_last_clock_data_value,effective_reverse_clock_value]
    simp
  have hy (i : Fin (p+1)) (hi : i.val<p) : effectiveCompleteMarkPrefix y i=m i.rev := by
    rw [effectiveCompleteMarkPrefix,dite_eq_left hi]
    change (effectiveLastClockData p (effectiveReverseClockData (p+1) m)).1 ⟨i.val,hi⟩=_
    rw [effective_last_clock_data_left,effective_reverse_clock_value]
    rfl
  have ho := effective_window_prefix_congr _ _ hy b s
  have hd (i : EffectivePathLifeKey (p+1)) :
      effectiveRightDeadline (fun j=>effectiveCompleteMarkPrefix y j.rev) p s i =
        effectiveRightDeadline m p s i := by
    unfold effectiveRightDeadline
    simpa only [Fin.rev_rev] using effective_left_deadline_prefix_congr _ _ hy s (effectivePathLifeRev i)
  simp only [←hb,effectiveLeftEmptySpokeCenter,effectiveSpokeRightArm,ho,hd]
  by_cases hT : b<s <;> by_cases hO : EffectiveOrderedMarkWindow (fun i=>m i.rev) p b s <;>
    simp [hT,hO]

theorem effective_empty_left_spoke_conditional_integral {p : ℕ}
    (μ : Fin (p+1)→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ) :
    let h : 0+(p+1)=p+1 := Nat.zero_add _
    (∫ z,effectiveVertexMeetingMarkKernel h ν t s z ∂Measure.pi μ) =
      ∫ b,effectiveLeftEmptySpokeCenter ν t s b *
        (∫ y,effectiveSpokeRightArm ν s b y ∂Measure.pi (fun i : Fin p=>μ (effectiveLastClockIndex p (.inl i)).rev))
        ∂μ ((Fin.last p).rev) := by
  dsimp only
  let μR : Fin (p+1)→Measure ℝ := fun i=>μ i.rev
  let X := Measure.pi (fun i : Fin p=>μR (effectiveLastClockIndex p (.inl i)))
  let e := (effectiveReverseClockData (p+1)).trans (effectiveLastClockData p)
  let f := fun b (y : Fin p→ℝ)=>effectiveSpokeRightArm ν s b y
  let c := effectiveLeftEmptySpokeCenter ν t s
  let K := fun w : (Fin p→ℝ)×ℝ=>c w.2*f w.2 w.1
  have hK : effectiveVertexMeetingMarkKernel (Nat.zero_add (p+1)) ν t s=K ∘ e :=
    funext (effective_empty_left_spoke_integrand_packed ν t s)
  have hPres := (effective_last_clock_data_preserves p μR).comp (effective_reverse_clock_preserves μ)
  change MeasurePreserving e (Measure.pi μ) (X.prod (μR (Fin.last p))) at hPres
  have hg := effective_spoke_kernel_integrable (Nat.zero_add (p+1)) μ ν t s
  rw [hK] at hg
  have hInt : Integrable K (X.prod (μR (Fin.last p))) :=
    (hPres.integrable_comp_emb e.measurableEmbedding).mp hg
  rw [hK]
  change (∫ w,K (e w) ∂Measure.pi μ)=_
  rw [hPres.integral_comp' K,integral_prod_symm _ hInt]
  simp only [K,integral_const_mul,f,c,X,μR]

#print axioms effective_empty_left_spoke_conditional_integral
end
end JSP960.TrueFourCycle
