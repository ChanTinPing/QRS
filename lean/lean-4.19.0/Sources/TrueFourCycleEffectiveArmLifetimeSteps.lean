module

public import TrueFourCycleEffectiveSharedMarkConditionalArms
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

/-- Each ordinary left arm transition pays exactly the arrival spoke and
one rim at its own mark, with the exterior source spoke paid once at
the outer deadline. -/
theorem effective_left_lifetime_product_by_steps {L k : ℕ}
    (marks : Fin L→ℝ) (t : ℝ)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] :
    (∏ i,effectiveDeadlineTail (ν i) (effectiveLeftDeadline marks k t i)) =
      offLifetimeTail (ν (.inl 0)) t *
        ∏ j : Fin L, if j.val<k then
          offLifetimeTail (ν (.inl j.succ)) (marks j) *
          offLifetimeTail (ν (.inr j)) (marks j)
        else 1 := by
  classical
  rw [Fintype.prod_sum_type,Fin.prod_univ_succ]
  have h0 : effectiveDeadlineTail (ν (.inl 0)) (effectiveLeftDeadline marks k t (.inl 0)) =
      offLifetimeTail (ν (.inl 0)) t := by simp [effectiveLeftDeadline,effectiveDeadlineTail,effectiveDeadlineSet,offLifetimeTail]
  rw [h0,mul_assoc,←prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j _
  have hh : j.succ.val≠0 := Nat.succ_ne_zero _
  have hLt : j.succ.val≤k ↔ j.val<k := by change j.val+1≤k ↔ _; omega
  have hIdx : (⟨j.succ.val-1,by have h:=j.isLt; omega⟩ : Fin L)=j := by
    apply Fin.ext
    change j.val+1-1=j.val
    omega
  simp only [effectiveLeftDeadline,dite_eq_right hh,hLt,hIdx]
  split <;> simp [effectiveDeadlineTail,effectiveDeadlineSet,offLifetimeTail]

/-- The right-arm mirror uses the arrival on the opposite endpoint
of each physical rim, not the original left arrival. -/
theorem effective_right_lifetime_product_by_steps {L k : ℕ}
    (marks : Fin L→ℝ) (t : ℝ)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] :
    (∏ i,effectiveDeadlineTail (ν i) (effectiveRightDeadline marks k t i)) =
      offLifetimeTail (ν (.inl (Fin.last L))) t *
        ∏ j : Fin L, if j.val<k then
          offLifetimeTail (ν (.inl j.succ.rev)) (marks j.rev) *
          offLifetimeTail (ν (.inr j.rev)) (marks j.rev)
        else 1 := by
  classical
  let e : EffectivePathLifeKey L ≃ EffectivePathLifeKey L :=
    ⟨effectivePathLifeRev,effectivePathLifeRev,effective_path_life_rev_rev,
      effective_path_life_rev_rev⟩
  let ν' := fun i=>ν (e i)
  have hSort : (∏ i,effectiveDeadlineTail (ν i) (effectiveRightDeadline marks k t i)) =
      ∏ i,effectiveDeadlineTail (ν' i)
        (effectiveLeftDeadline (fun j=>marks j.rev) k t i) := by
    have he (i : EffectivePathLifeKey L) : e i=effectivePathLifeRev i := rfl
    rw [←e.prod_comp]
    simp [ν',he,effectiveRightDeadline,effective_path_life_rev_rev]
  rw [hSort,effective_left_lifetime_product_by_steps]
  rfl

#print axioms effective_left_lifetime_product_by_steps
#print axioms effective_right_lifetime_product_by_steps
end
end JSP960.TrueFourCycle
