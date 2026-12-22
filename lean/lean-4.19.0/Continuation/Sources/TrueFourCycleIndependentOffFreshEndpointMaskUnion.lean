module

public import TrueFourCycleIndependentOffFreshActualTrunkRow
public import TrueFourCycleIndependentOffFreshBridgeLongPropagate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- The normalized loss from the actual repeated-vertex and banned
label walk masks is paid at the conditioned endpoint scale. The
prescribed start/end closure is excluded from the bad roster
before applying this inequality. -/
theorem off_fresh_link_endpoint_remove_masks {Z A B : Type*}
    (all good : Finset Z) (rep : Finset A) (ban : Finset B)
    (repeatSlices : A→Finset Z) (banSlices : B→Finset Z)
    (weight atom center ε : ℝ) (hw : 0≤weight)
    (hGood : good⊆all)
    (hAll : |(all.card:ℝ)*weight-center|≤ε)
    (hCover : all\good⊆rep.biUnion repeatSlices∪ban.biUnion banSlices)
    (hRepeat : ∀ a∈rep,((repeatSlices a).card:ℝ)*weight≤atom)
    (hBan : ∀ b∈ban,((banSlices b).card:ℝ)*weight≤atom) :
    |(good.card:ℝ)*weight-center|≤ε+((rep.card:ℝ)+ban.card)*atom := by
  have hCount : (all\good).card≤
      (∑ a∈rep,(repeatSlices a).card)+(∑ b∈ban,(banSlices b).card) :=
    (Finset.card_le_card hCover).trans
      (Finset.card_union_le _ _ |>.trans
        (Nat.add_le_add (Finset.card_biUnion_le) (Finset.card_biUnion_le)))
  have hCount' : ((all\good).card:ℝ)≤
      (∑ a∈rep,((repeatSlices a).card:ℝ))+(∑ b∈ban,((banSlices b).card:ℝ)) := by exact_mod_cast hCount
  have hLost : ((all\good).card:ℝ)*weight≤((rep.card:ℝ)+ban.card)*atom := by
    refine (mul_le_mul_of_nonneg_right hCount' hw).trans ?_
    rw [add_mul,Finset.sum_mul,Finset.sum_mul,add_mul]
    exact add_le_add
      ((Finset.sum_le_sum hRepeat).trans_eq (by simp [nsmul_eq_mul]))
      ((Finset.sum_le_sum hBan).trans_eq (by simp [nsmul_eq_mul]))
  have hCard : (good.card:ℝ) = (all.card:ℝ)-((all\good).card:ℝ) := by
    have hN := Finset.card_sdiff_of_subset hGood
    have hGC := Finset.card_le_card hGood
    have hSum : (all.card : ℝ) = (good.card : ℝ) + ((all\good).card : ℝ) := by
      exact_mod_cast (show all.card = good.card + (all\good).card by omega)
    linarith only [hSum]
  rw [hCard,sub_mul,sub_right_comm]
  refine (show |(all.card:ℝ)*weight-center-((all\good).card:ℝ)*weight| ≤
      |(all.card:ℝ)*weight-center|+|((all\good).card:ℝ)*weight| from by
    simpa only [sub_eq_add_neg,abs_neg] using
      abs_add_le ((all.card:ℝ)*weight-center) (-(((all\good).card:ℝ)*weight))).trans ?_
  rw [abs_of_nonneg (mul_nonneg (by positivity) hw)]
  exact add_le_add hAll hLost

#print axioms off_fresh_link_endpoint_remove_masks
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
