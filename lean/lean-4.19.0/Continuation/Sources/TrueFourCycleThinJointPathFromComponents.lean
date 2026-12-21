module

public import TrueFourCycleTerminalFromJointThinPath
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators Topology
noncomputable section

/-- A deterministic finite partition of the signed thin path admits
cumulative probability bounds for its components. The approximation and
all components are evaluated on the same accepted trace. -/
theorem native_thin_signed_path_small_of_component_tails
    {I : Type*} [Fintype I] (base : Offer)
    (F : ℕ→∀ n,PrefixTrace (lowerCommonSteps n)→I→ℝ)
    (hApprox : ∀ (r : ℕ) (η : ℝ),0<η→
      ∀ᶠ n : ℕ in atTop,∀ w,
        traceGood (offLongRootJointGuard r n) 0 (physicalCompleteGraph n) w →
        |ordinaryNativeThinSignedPrefixSum n base w-∑ i,F r n w i|≤η*(n:ℝ)^(3/2:ℝ))
    (hBills : ∀ (r : ℕ) (i : I) (η : ℝ),0<η→
      Tendsto (fun n=>prob (independentOffPrefixLaw n) (fun w=>decide
        (traceGood (offLongRootJointGuard r n) 0 (physicalCompleteGraph n) w ∧
          η*(n:ℝ)^(3/2:ℝ)< |F r n w i|))) atTop (𝓝 0)) :
    NativeThinSignedPathSmall base := by
  intro r δ hδ
  let η := δ/(2*((Fintype.card I:ℝ)+1))
  have hη : 0<η := by unfold η; positivity
  let P (n : ℕ) := independentOffPrefixLaw n
  let keep (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    traceGood (offLongRootJointGuard r n) 0 (physicalCompleteGraph n) w
  let B (n : ℕ) (i : I) (w : PrefixTrace (lowerCommonSteps n)) :=
    decide (keep n w ∧ η*(n:ℝ)^(3/2:ℝ)< |F r n w i|)
  have hBills' (i : I) : Tendsto (fun n=>prob (P n) (B n i)) atTop (𝓝 0) :=
    hBills r i η hη
  have hLim : Tendsto (fun n=>∑ i,prob (P n) (B n i)) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using
      (tendsto_finset_sum (s:=(Finset.univ : Finset I)) (fun i _=>hBills' i))
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hLim
  · unfold prob
    exact sum_nonneg (fun w hw=>mul_nonneg ((P n).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num))
  · filter_upwards [hApprox r (δ/2) (by positivity)] with n hApprox
    apply prob_cover
    intro w _ hw
    let X := (n:ℝ)^(3/2:ℝ)
    let A := ordinaryNativeThinSignedPrefixSum n base w
    let S := ∑ i,F r n w i
    have hw' : keep n w ∧ δ*X< |A| := of_decide_eq_true hw
    by_contra hNone
    have hSmall (i : I) : |F r n w i|≤η*X := le_of_not_gt (fun H=>
      hNone ⟨i,mem_univ _,decide_eq_true ⟨hw'.1,H⟩⟩)
    have hX0 : 0≤X := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hBudget : (Fintype.card I:ℝ)*(η*X)≤(δ/2)*X := by
      have hC : (0:ℝ)≤Fintype.card I := Nat.cast_nonneg _
      apply (show (Fintype.card I:ℝ)*(η*X) ≤
          ((Fintype.card I:ℝ)+1)*(η*X) from
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (mul_nonneg hη.le hX0)).trans_eq
      unfold η
      field_simp [show (Fintype.card I:ℝ)+1≠0 by linarith]
      ring
    have hS : |S|≤(δ/2)*X := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine (sum_le_sum (fun i _=>hSmall i)).trans ?_
      simpa only [sum_const,card_univ,nsmul_eq_mul] using hBudget
    have hA := hApprox w hw'.1
    have hSplit := abs_add_le (A-S) S
    rw [sub_add_cancel] at hSplit
    linarith only [hw'.2,hA,hS,hSplit]

#print axioms native_thin_signed_path_small_of_component_tails
end
end JSP960.TrueFourCycle
