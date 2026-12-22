module

public import TrueFourCycleStampedWord
@[expose] public section

/-! Absolute marked errors require summing over pivots, not merely
bounding the probability that some pivot fails. A pivot-stamped code
belongs to only one pivot in a fixed host, so this summation costs
no extra factor equal to the total pivot roster. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.CodegreeMomentAssembly MeasureTheory
open scoped BigOperators
noncomputable section

theorem mixed_marked_clock_cover
    {H I : Type*} {X : H → Type*} [∀ h, MeasurableSpace (X h)] [Fintype I]
    {J : Type*} [Fintype J]
    (prefixes : OutcomeLaw H) (clock : (h : H) → Measure (X h))
    (hFinite : ∀ h, IsFiniteMeasure (clock h))
    (A : I → (h : H) → Set (X h))
    (covered : J → (h : H) → Set (X h))
    (mark : J → H → Option I) (ok : J → H → Bool) (upper : J → ℝ)
    (hNonneg : ∀ c, 0 ≤ upper c)
    (hCover : ∀ i h, h ∈ prefixes.outcomes → ∀ x ∈ A i h,
      ∃ c, mark c h = some i ∧ x ∈ covered c h)
    (hSupport : ∀ c h, ∀ x ∈ covered c h, ok c h = true)
    (hBound : ∀ c h, h ∈ prefixes.outcomes → ok c h = true →
      (clock h (covered c h)).toReal ≤ upper c) :
    (∑ i, mixedClockMass prefixes clock (A i)) ≤ ∑ c, prob prefixes (ok c) * upper c := by
  classical
  let gate (i : I) (c : J) (h : H) := ok c h && decide (mark c h = some i)
  let part (i : I) (c : J) (h : H) := if mark c h = some i then covered c h else ∅
  have hEach (i : I) : mixedClockMass prefixes clock (A i) ≤
      ∑ c, prob prefixes (gate i c)*upper c := by
    apply mixed_clock_cover prefixes clock hFinite (A i) (part i) (gate i) upper
    · intro h hh x hx
      obtain ⟨c,hc,hM⟩ := hCover i h hh x hx
      exact ⟨c,by simpa only [part,hc,ite_eq_left] using hM⟩
    · intro c h x hx
      by_cases hh : mark c h = some i
      · have hM : x ∈ covered c h := by simpa only [part,hh,ite_eq_left] using hx
        simp [gate,hh,hSupport c h x hM]
      · simp [part,hh] at hx
    · intro c h hh hg
      have hk := Bool.and_eq_true_iff.mp hg
      have hm := of_decide_eq_true hk.2
      simpa only [part,hm,ite_eq_left] using hBound c h hh hk.1
  have hSum (c : J) : (∑ i, prob prefixes (gate i c)) ≤ prob prefixes (ok c) := by
    unfold prob
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun h hh => ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (prefixes.weight_nonneg h hh)
    by_cases hc : ok c h
    · cases hm : mark c h with
      | none => simp [gate,hc,hm,bit]
      | some i => simp [gate,hc,hm,bit]
    · simp [gate,hc,bit]
  calc
    _ ≤ ∑ i, ∑ c, prob prefixes (gate i c)*upper c :=
      Finset.sum_le_sum fun i _ => hEach i
    _ = ∑ c, (∑ i, prob prefixes (gate i c))*upper c := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hSum c) (hNonneg c)

end
end JSP960.TrueFourCycle

