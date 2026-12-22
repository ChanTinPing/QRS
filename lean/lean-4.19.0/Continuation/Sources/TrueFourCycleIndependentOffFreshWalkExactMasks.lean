module

public import TrueFourCycleIndependentOffFreshWalkJoinWeight
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators Matrix
noncomputable section

/-- A named interior hit restricts a literal normalized tape to
exactly two matrix factors meeting at that fixed label. -/
theorem off_fresh_walk_named_hit_exact {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (x z y : I) (t s : ℕ) :
    (∑ p : OffFreshWalkCode I t,∑ q : OffFreshWalkCode I s,
      if offFreshWalkTapeLast t x p=z then
        offFreshWalkClosedWeight K (s+t) x (offFreshJoinWalkCodes t s p q) y else 0)=
      (K^t) x z*(K^s) z y := by
  have hPt (p : OffFreshWalkCode I t) (q : OffFreshWalkCode I s) :
      (if offFreshWalkTapeLast t x p=z then
        offFreshWalkClosedWeight K (s+t) x (offFreshJoinWalkCodes t s p q) y else 0)=
        offFreshWalkClosedWeight K t x p z*offFreshWalkClosedWeight K s z q y := by
    by_cases hp : offFreshWalkTapeLast t x p=z
    · rw [ite_eq_left hp,off_fresh_closed_weight_join,hp]
    · rw [ite_eq_right hp,off_fresh_closed_weight_zero_if_other_end K t x p z hp,zero_mul]
  simp_rw [hPt,←Finset.mul_sum]
  rw [off_fresh_sum_native_walk_weight,←Finset.sum_mul,off_fresh_sum_native_walk_weight]

/-- Exactly pay the slice v_i=v_j of the original endpoint
walk. The middle matrix is evaluated on the diagonal; the two
outer factors retain their fixed endpoints. -/
theorem off_fresh_walk_repeated_hit_exact {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (x y : I) (a d b : ℕ) :
    (∑ z : I,∑ p : OffFreshWalkCode I a,∑ q : OffFreshWalkCode I d,∑ r : OffFreshWalkCode I b,
      if offFreshWalkTapeLast a x p=z ∧ offFreshWalkTapeLast d z q=z then
        offFreshWalkClosedWeight K (b+d+a) x
          (offFreshJoinWalkCodes a (b+d) p (offFreshJoinWalkCodes d b q r)) y else 0)=
      ∑ z,(K^a) x z*(K^d) z z*(K^b) z y := by
  apply Finset.sum_congr rfl
  intro z _
  have hPt (p : OffFreshWalkCode I a) (q : OffFreshWalkCode I d) (r : OffFreshWalkCode I b) :
      (if offFreshWalkTapeLast a x p=z ∧ offFreshWalkTapeLast d z q=z then
        offFreshWalkClosedWeight K (b+d+a) x
          (offFreshJoinWalkCodes a (b+d) p (offFreshJoinWalkCodes d b q r)) y else 0)=
      offFreshWalkClosedWeight K a x p z * (offFreshWalkClosedWeight K d z q z *
        offFreshWalkClosedWeight K b z r y) := by
    by_cases hp : offFreshWalkTapeLast a x p=z
    · by_cases hq : offFreshWalkTapeLast d z q=z
      · rw [ite_eq_left ⟨hp,hq⟩,off_fresh_closed_weight_join,hp,off_fresh_closed_weight_join,hq]
      · rw [ite_eq_right (fun h=>hq h.2),off_fresh_closed_weight_zero_if_other_end K d z q z hq,
          zero_mul,mul_zero]
    · rw [ite_eq_right (fun h=>hp h.1),off_fresh_closed_weight_zero_if_other_end K a x p z hp,zero_mul]
  simp_rw [hPt,←Finset.mul_sum,off_fresh_sum_native_walk_weight,←Finset.sum_mul]
  simp only [off_fresh_sum_native_walk_weight,mul_assoc]

#print axioms off_fresh_walk_named_hit_exact
#print axioms off_fresh_walk_repeated_hit_exact
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
