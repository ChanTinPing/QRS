module

public import TrueFourCycleEffectiveSignedResourceProxyPathFullPassiveRebase
public import TrueFourCycleEffectiveSignedResourceProxyPathPositiveJointClock
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

private theorem effective_proxy_mark_deadline_in_unit {L : ℕ}
    (marks : Fin L→ℝ) (hM : ∀ j,marks j∈Icc (0:ℝ) 1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (k : ℕ) (i : EffectivePathLifeKey L)
    {x : ℝ} (hx : effectiveLeftDeadline marks k t i=some x) :
    x∈Icc (0:ℝ) 1 := by
  cases i with
  | inl i =>
    simp only [effectiveLeftDeadline] at hx
    split at hx
    · exact (Option.some.inj hx) ▸ ht
    · split at hx
      · exact (Option.some.inj hx) ▸ hM _
      · cases hx
  | inr i =>
    simp only [effectiveLeftDeadline] at hx
    split at hx
    · exact (Option.some.inj hx) ▸ hM i
    · cases hx

private theorem effective_proxy_deadline_product_upper
    {I : Type*} [Fintype I] (a b : I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (a i)] [∀ i,IsProbabilityMeasure (b i)]
    {B : ℝ} (hB : 1≤B)
    (h : ∀ i x,x∈Icc (0:ℝ) 1 → offLifetimeTail (a i) x≤B*offLifetimeTail (b i) x)
    (d : I→Option ℝ) (hd : ∀ i x,d i=some x→x∈Icc (0:ℝ) 1) :
    (∏ i,effectiveDeadlineTail (a i) (d i)) ≤
      B^(Fintype.card I)*(∏ i,effectiveDeadlineTail (b i) (d i)) := by
  calc
    _ ≤ ∏ i,B*effectiveDeadlineTail (b i) (d i) := by
      apply Finset.prod_le_prod
      · intro i _
        exact ENNReal.toReal_nonneg
      · intro i _
        cases hi : d i with
        | none => simpa only [hi,effectiveDeadlineTail,effectiveDeadlineSet,measure_univ,
            ENNReal.toReal_one,mul_one] using hB
        | some x =>
          simpa only [hi, effectiveDeadlineTail, effectiveDeadlineSet, offLifetimeTail]
            using h i x (hd i x hi)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ]

/-- On the genuinely long but still effective part of a native core
only a fixed multiplicative upper tail is required. Each lifetime
bank is charged once inside the joint sector and once per independent
probe in the duplicated sector. No relative small-error or log²
cutoff premise is used here. -/
theorem effective_proxy_coarse_probe_weight_dominance
    {L : ℕ} (a b : EffectivePathLifeKey L→Measure ℝ)
    [∀ i,IsProbabilityMeasure (a i)] [∀ i,IsProbabilityMeasure (b i)]
    {B : ℝ} (hB : 1≤B)
    (h : ∀ i x,x∈Icc (0:ℝ) 1 → offLifetimeTail (a i) x≤B*offLifetimeTail (b i) x)
    (marks : Fin L→ℝ) (hM : ∀ j,marks j∈Icc (0:ℝ) 1)
    {t s : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1)
    (k l : ℕ) :
    let P := B^(Fintype.card (EffectivePathLifeKey L))
    effectiveLeftMarkWeight a k t marks≤P*effectiveLeftMarkWeight b k t marks ∧
    effectiveRightMarkWeight a l s marks≤P*effectiveRightMarkWeight b l s marks ∧
    effectiveJointMarkWeight a k l t s marks≤P*effectiveJointMarkWeight b k l t s marks := by
  classical
  intro P
  let d := effectiveLeftDeadline marks k t
  let e := effectiveRightDeadline marks l s
  have hd : ∀ i x,d i=some x→x∈Icc (0:ℝ) 1 :=
    fun i _=>effective_proxy_mark_deadline_in_unit marks hM ht k i
  have he : ∀ i x,e i=some x→x∈Icc (0:ℝ) 1 := by
    intro i x hx
    exact effective_proxy_mark_deadline_in_unit (fun j=>marks j.rev) (fun j=>hM j.rev)
      hs l (effectivePathLifeRev i) hx
  have hde : ∀ i x,effectiveDeadlineMerge (d i) (e i)=some x→x∈Icc (0:ℝ) 1 := by
    intro i x hx
    cases h₁ : d i <;> cases h₂ : e i <;>
      rw [h₁,h₂] at hx <;> simp only [effectiveDeadlineMerge,Option.some.injEq] at hx
    · cases hx
    · subst x
      exact he _ _ h₂
    · subst x
      exact hd _ _ h₁
    · subst x
      exact ⟨(hd _ _ h₁).1.trans (le_max_left _ _),max_le (hd _ _ h₁).2 (he _ _ h₂).2⟩
  constructor
  · unfold effectiveLeftMarkWeight
    split <;> rename_i H
    · simpa only [if_pos H] using effective_proxy_deadline_product_upper a b hB h d hd
    · simp only [if_neg H,mul_zero,le_refl]
  constructor
  · unfold effectiveRightMarkWeight
    split <;> rename_i H
    · simpa only [if_pos H] using effective_proxy_deadline_product_upper a b hB h e he
    · simp only [if_neg H,mul_zero,le_refl]
  · unfold effectiveJointMarkWeight
    split <;> rename_i H
    · simpa only [if_pos H] using
        effective_proxy_deadline_product_upper a b hB h (fun i=>effectiveDeadlineMerge (d i) (e i)) hde
    · simp only [if_neg H,mul_zero,le_refl]

#print axioms effective_proxy_coarse_probe_weight_dominance
end
end JSP960.TrueFourCycle
