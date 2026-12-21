module

public import TrueFourCycleIndependentOffActualMiddlePrice
public import TrueFourCycleIndependentOffSignedDebtTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter
open JSP960.CodegreeMomentAssembly JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators Topology
noncomputable section

/-- Remove an absolutely paid part of the original signed
telescoping sum without conditioning the prefix law. -/
theorem off_paid_trace_one_sided_tail {X : ℕ→Type*}
    (Law : ∀ n,OutcomeLaw (X n))
    (good : ∀ n,X n→Bool) (F S E : ∀ n,X n→ℝ) (b : ℕ→ℝ)
    (hGuard : Tendsto (fun n=>prob (Law n) (fun z=> !(good n z))) atTop (𝓝 0))
    (hBad : Tendsto (fun n=>prob (Law n) (fun z=>decide (S n z < - b n))) atTop (𝓝 0))
    (hDecomp : ∀ n z,good n z=true→ F n z=S n z+E n z)
    (hPaid : ∀ᶠ n in atTop,∀ z,good n z=true→|E n z|≤b n) :
    Tendsto (fun n=>prob (Law n) (fun z=>decide (F n z < - 2*b n))) atTop (𝓝 0) := by
  have hUpper := hGuard.add hBad
  simp only [add_zero] at hUpper
  apply squeeze_zero' _ _ hUpper
  · exact Filter.Eventually.of_forall fun n => by
      unfold prob
      apply Finset.sum_nonneg
      intro x hx
      apply mul_nonneg ((Law n).weight_nonneg x hx)
      unfold bit
      split <;> norm_num
  · filter_upwards [hPaid] with n hN
    refine le_trans ?_ (finite_prob_or_bound (Law n) _ _)
    apply BookJointSurvival.prob_mono_on
    intro x _ hx
    change decide (F n x < - 2*b n)=true at hx
    by_cases hGood : good n x=true
    · have hb := (abs_le.mp (hN x hGood)).1
      have hf := of_decide_eq_true hx
      have hs : S n x < - b n := by linarith only [hb,hf,hDecomp n x hGood]
      simp [hGood,hs]
    · have h0 : good n x=false := Bool.eq_false_iff.mpr hGood
      simp [h0]

theorem off_middle_trace_bound (L : ℕ) (middle : ℕ→ℝ) (B : ℝ)
    (h : ∀ i<L,|middle i|≤B) :
    |∑ i∈Finset.range L,middle i|≤(L:ℝ)*B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i∈Finset.range L,B :=
      Finset.sum_le_sum fun i hi=>h i (Finset.mem_range.mp hi)
    _ = _ := by simp

end
end JSP960.TrueFourCycle
