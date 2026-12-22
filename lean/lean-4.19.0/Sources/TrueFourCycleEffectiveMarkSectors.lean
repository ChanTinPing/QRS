module

public import TrueFourCycleEffectivePathFactorOrdered
public import TrueFourCycleEffectiveDisjointMarks
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem effective_two_shared_marks_no_joint {L k l : ℕ}
    (hk : k≤L) (hl : l≤L) (h : L+2≤k+l) (marks : Fin L→ℝ) (t s : ℝ)
    (ha : EffectiveOrderedMarkPrefix marks k t)
    (hb : EffectiveOrderedMarkPrefix (fun i=>marks i.rev) l s) : False := by
  let i : Fin L := ⟨L-l,by omega⟩
  let j : Fin L := ⟨L-l+1,by omega⟩
  have hij : i.val<j.val := by dsimp [i,j]; omega
  have hj : j.val<k := by dsimp [j]; omega
  have hji : j.rev.val < i.rev.val := by rw [Fin.val_rev,Fin.val_rev]; dsimp [i,j]; omega
  have hi : i.rev.val<l := by rw [Fin.val_rev]; dsimp [i]; omega
  have h₁ := ha.2 i j hij hj
  have h₂ := hb.2 j.rev i.rev hji hi
  simp only [Fin.rev_rev] at h₂
  exact (lt_asymm h₁ h₂)

theorem effective_mark_order_congr {L k : ℕ} {marks other : Fin L→ℝ} (t : ℝ)
    (h : ∀ i : Fin L,i.val<k→marks i=other i) :
    EffectiveOrderedMarkPrefix marks k t ↔ EffectiveOrderedMarkPrefix other k t := by
  unfold EffectiveOrderedMarkPrefix
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨fun j hj=>?_ , fun i j hij hj=>?_⟩
    · rw [←h j hj]; exact h₁ j hj
    · rw [←h j hj,←h i (hij.trans hj)]; exact h₂ i j hij hj
  · rintro ⟨h₁,h₂⟩
    refine ⟨fun j hj=>?_ , fun i j hij hj=>?_⟩
    · rw [h j hj]; exact h₁ j hj
    · rw [h j hj,h i (hij.trans hj)]; exact h₂ i j hij hj

theorem effective_left_deadline_congr {L k : ℕ} {marks other : Fin L→ℝ} (t : ℝ)
    (h : ∀ i : Fin L,i.val<k→marks i=other i) :
    effectiveLeftDeadline marks k t=effectiveLeftDeadline other k t := by
  funext i
  cases i with
  | inl i =>
    by_cases h0 : i.val=0
    · rw [effectiveLeftDeadline,effectiveLeftDeadline,dite_eq_left h0,dite_eq_left h0]
    · by_cases hi : i.val≤k
      · rw [effectiveLeftDeadline,effectiveLeftDeadline,dite_eq_right h0,dite_eq_right h0,ite_eq_left hi,ite_eq_left hi]
        rw [h _ (by change i.val-1 < k; omega)]
      · rw [effectiveLeftDeadline,effectiveLeftDeadline,dite_eq_right h0,dite_eq_right h0,ite_eq_right hi,ite_eq_right hi]
  | inr i =>
    by_cases hi : i.val<k
    · rw [effectiveLeftDeadline,effectiveLeftDeadline,ite_eq_left hi,ite_eq_left hi,h i hi]
    · rw [effectiveLeftDeadline,effectiveLeftDeadline,ite_eq_right hi,ite_eq_right hi]

def effectiveLeftMarkWeight {L : ℕ} (ν : EffectivePathLifeKey L→Measure ℝ)
    (k : ℕ) (t : ℝ) (marks : Fin L→ℝ) : ℝ :=
  if EffectiveOrderedMarkPrefix marks k t
  then ∏ i,effectiveDeadlineTail (ν i) (effectiveLeftDeadline marks k t i)
  else 0

def effectiveRightMarkWeight {L : ℕ} (ν : EffectivePathLifeKey L→Measure ℝ)
    (k : ℕ) (t : ℝ) (marks : Fin L→ℝ) : ℝ :=
  if EffectiveOrderedMarkPrefix (fun j=>marks j.rev) k t
  then ∏ i,effectiveDeadlineTail (ν i) (effectiveRightDeadline marks k t i)
  else 0

theorem effective_shared_vertex_independent_mark_comparator {L k l : ℕ} (h : k+l=L)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ) :
    (∫ x, effectiveLeftMarkWeight ν k t x * effectiveRightMarkWeight ν l s x ∂Measure.pi μ) =
       (∫ x, effectiveLeftMarkWeight ν k t x ∂Measure.pi μ) *
       (∫ x, effectiveRightMarkWeight ν l s x ∂Measure.pi μ) := by
  classical
  refine effective_integral_mark_functions_from_disjoint_readsets μ (fun j=>j.val<k) _ _ ?_ ?_
  · intro x y hXY
    unfold effectiveLeftMarkWeight
    rw [propext (effective_mark_order_congr t hXY),effective_left_deadline_congr t hXY]
  · intro x y hXY
    have hRev (i : Fin L) (hi : i.val<l) : x i.rev=y i.rev := by
      apply hXY
      rw [Fin.val_rev]
      omega
    unfold effectiveRightMarkWeight
    have hD : effectiveRightDeadline x l s=effectiveRightDeadline y l s := by
      funext i
      unfold effectiveRightDeadline
      rw [effective_left_deadline_congr s hRev]
    rw [propext (effective_mark_order_congr s hRev),hD]

#print axioms effective_two_shared_marks_no_joint
#print axioms effective_shared_vertex_independent_mark_comparator
end
end JSP960.TrueFourCycle
