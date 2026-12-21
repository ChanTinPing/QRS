module

public import CriticalQueryTrueResidualForestInducedBad
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
universe u
variable {X : Type u} [DecidableEq X]

/-- Exact union split before normalizing. The sibling bad count is evaluated
with the actual labels of the previously completed child forest. -/
theorem forest_bad_count_split (H : Finset X) (G : SimpleGraph X) (c s : ForestShape)
    (p : Option X) (S : Finset X) :
    forestBadCount H G (.cons c s) p S ≤
      forestFirstBadCount H G c s p S +
      (∑ x ∈ forestAllowed H G p,forestBadCount H G c (some x) (insert x S)*
        ((forestLabelings H G s p).card:ℝ)) +
      (∑ x ∈ forestAllowed H G p,∑ a ∈ forestLabelings H G c (some x),
        forestBadCount H G s p (insert x (S ∪ forestLabelUsed c a))) := by
  classical
  unfold forestFirstBadCount
  conv_lhs => unfold forestBadCount
  rw [forest_labeling_bad_count_rec,forest_labeling_bad_count_rec]
  have hO : ∀ x a d,
      (if forestBad G (.cons c s) p S (x,a,d) then (1:ℝ) else 0) ≤
        (if forestLocalObstruction G p S x then (1:ℝ) else 0) +
        (if forestBad G c (some x) (insert x S) a then (1:ℝ) else 0) +
        (if forestBad G s p (insert x (S ∪ forestLabelUsed c a)) d then (1:ℝ) else 0) := by
    intro x a d
    simp only [forestBad]
    by_cases h1 : forestLocalObstruction G p S x <;>
      by_cases h2 : forestBad G c (some x) (insert x S) a <;>
      by_cases h3 : forestBad G s p (insert x (S ∪ forestLabelUsed c a)) d <;>
      simp [h1,h2,h3]
  have hh := sum_le_sum (s := forestAllowed H G p)
    (fun x hx=>sum_le_sum (s := forestLabelings H G c (some x))
      (fun a ha=>sum_le_sum (s := forestLabelings H G s p) (fun d hd=>hO x a d)))
  simp only [sum_add_distrib] at hh
  apply hh.trans_eq
  congr 1
  · congr 1
    apply sum_congr rfl
    intro x hx
    simp only [sum_const,nsmul_eq_mul,←mul_sum,←sum_filter,forestBadCount]
    simp
    ring
  · apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro a ha
    simp [forestBadCount,←sum_filter]

end
end JSP960.CriticalQuery.FixedSample
