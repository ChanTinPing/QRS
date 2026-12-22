module

public import TrueFourCycleEffectiveSignedResourceProxyPathTailRectangle
public import TrueFourCycleEffectiveProbeMarginals
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped BigOperators Classical
noncomputable section

theorem effective_proxy_left_deadline_below_one {L k : ℕ} {marks : Fin L→ℝ}
    {t : ℝ} (ht : t≤1) (ho : EffectiveOrderedMarkPrefix marks k t)
    (i : EffectivePathLifeKey L) {x : ℝ}
    (hx : effectiveLeftDeadline marks k t i=some x) : x≤1 := by
  cases i with
  | inl i =>
    simp only [effectiveLeftDeadline] at hx
    split at hx
    · injection hx with he
      exact he ▸ ht
    · rename_i hn
      split at hx
      · rename_i hk
        injection hx with he
        exact he ▸ (ho.1 ⟨i.val-1,by omega⟩ (by
          change i.val-1<k
          omega)).le.trans ht
      · cases hx
  | inr j =>
    simp only [effectiveLeftDeadline] at hx
    split at hx
    · rename_i hj
      injection hx with he
      exact he ▸ (ho.1 j hj).le.trans ht
    · cases hx

theorem effective_proxy_right_deadline_below_one {L k : ℕ} {marks : Fin L→ℝ}
    {t : ℝ} (ht : t≤1)
    (ho : EffectiveOrderedMarkPrefix (fun j=>marks j.rev) k t)
    (i : EffectivePathLifeKey L) {x : ℝ}
    (hx : effectiveRightDeadline marks k t i=some x) : x≤1 :=
  effective_proxy_left_deadline_below_one ht ho (effectivePathLifeRev i) hx

/-- Product-space invariance with the random named marks still in place. -/
theorem effective_proxy_extended_marked_rectangle {I X : Type*} [Fintype I]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : I→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (p : X→Prop) [DecidablePred p] (l r : X→I→Option ℝ)
    (hl : ∀ x,p x→∀ i t,l x i=some t→t≤1)
    (hr : ∀ x,p x→∀ i t,r x i=some t→t≤1)
    (A : Set (X×(I→ℝ)))
    (hA : A={z : X×(I→ℝ) | p z.1 ∧
      ∀ i,z.2 i∈effectiveDeadlineSet (l z.1 i) ∧ z.2 i∈effectiveDeadlineSet (r z.1 i)})
    (hm : MeasurableSet A) :
    ((μ.prod (Measure.pi (fun i=>effectiveProxyPortTailExtension (ν i)))) A).toReal =
    ((μ.prod (Measure.pi ν)) A).toReal := by
  let ν' := fun i=>effectiveProxyPortTailExtension (ν i)
  let : ∀ i,IsProbabilityMeasure (ν' i) := fun i=>inferInstance
  change ((μ.prod (Measure.pi ν')) A).toReal = _
  rw [hA] at hm ⊢
  rw [effective_marked_lifetime_rectangle_real μ ν' p l r hm,
    effective_marked_lifetime_rectangle_real μ ν p l r hm]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : p x
  · simp only [ite_eq_left hx]
    simpa only [effectiveDeadline_pi_mass] using
      effective_proxy_extended_deadline_rectangle ν (l x) (r x) (hl x hx) (hr x hx)
  · simp only [ite_eq_right hx]

#print axioms effective_proxy_extended_marked_rectangle
end
end JSP960.TrueFourCycle
