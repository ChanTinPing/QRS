module

public import TrueFourCycleEffectiveSignedResourceProxyPathTailExtension
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset
open scoped BigOperators
noncomputable section

theorem effective_proxy_extended_deadline_tail (ν : Measure ℝ) (d : Option ℝ)
    (hd : ∀ t, d=some t→t≤1) :
    effectiveDeadlineTail (effectiveProxyPortTailExtension ν) d=effectiveDeadlineTail ν d := by
  cases d with
  | none =>
      simp only [effectiveDeadlineTail,effectiveDeadlineSet,
        effective_proxy_port_tail_extension_univ]
  | some t =>
      exact effective_proxy_port_tail_extension_same_physical ν (hd t rfl)

/-- One exact probe rectangle, with overlaps retained as maxima on the
same coordinates. No atomless or continuity assumption is needed for
this invariance under extending the off-window measure. -/
theorem effective_proxy_extended_deadline_rectangle {I : Type*} [Fintype I]
    (ν : I→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (l r : I→Option ℝ)
    (hl : ∀ i t, l i=some t→t≤1) (hr : ∀ i t, r i=some t→t≤1) :
    ((Measure.pi (fun i=>effectiveProxyPortTailExtension (ν i)))
      {x : I→ℝ | ∀ i, x i∈effectiveDeadlineSet (l i) ∧
        x i∈effectiveDeadlineSet (r i)}).toReal =
    ((Measure.pi ν)
      {x : I→ℝ | ∀ i, x i∈effectiveDeadlineSet (l i) ∧
        x i∈effectiveDeadlineSet (r i)}).toReal := by
  letI : ∀ i, IsProbabilityMeasure (effectiveProxyPortTailExtension (ν i)) :=
    fun i=>effectiveProxyPortTailExtension_probability (ν i)
  rw [effectiveDeadline_pi_mass,effectiveDeadline_pi_mass]
  refine Finset.prod_congr rfl fun i _=>effective_proxy_extended_deadline_tail _ _ ?_
  intro t ht
  cases hL : l i <;> cases hR : r i
  · simp [effectiveDeadlineMerge,hL,hR] at ht
  · exact hr i t (by simpa only [effectiveDeadlineMerge,hL,hR] using ht)
  · exact hl i t (by simpa only [effectiveDeadlineMerge,hL,hR] using ht)
  · rename_i x y
    have h : max x y=t := by simpa only [effectiveDeadlineMerge,hL,hR,Option.some.injEq] using ht
    exact h ▸ max_le (hl i x hL) (hr i y hR)

#print axioms effective_proxy_extended_deadline_rectangle
end
end JSP960.TrueFourCycle
