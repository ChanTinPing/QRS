module

public import CriticalQueryTrueResidualForestChordPathKernel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

/-- Literal joint count: conditioning the current label leaves the actual
child homomorphism law and the untouched sibling factor. -/
theorem forest_mark_root_child_joint_count (H : Finset X) (G : SimpleGraph X)
    (c s : ForestShape) (p : Option X) (i : ForestPosition c) (x y : X) :
    ((forestLabelings H G (.cons c s) p).filter (fun a=>
      forestLabelRoot a=x ∧ forestPosLabel (.cons c s) a (.inr (.inl i))=y)).card =
      if x∈forestAllowed H G p then
        forestMarkCount H G c (some x) i y * (forestLabelings H G s p).card else 0 := by
  classical
  let L := fun z b=>z=x ∧ forestPosLabel c b i=y
  have hr := forest_labelings_filtered_card_rec H G c s p L (fun _ _=>True)
  change ((forestLabelings H G (.cons c s) p).filter (fun a=> L a.1 a.2.1)).card=_
  have hfilter : ∀ z,
      ((forestLabelings H G c (some z)).filter (L z)).card =
        if z=x then forestMarkCount H G c (some z) i y else 0 := by
    intro z
    by_cases h : z=x
    · simp [L,h,forestMarkCount]
    · simp [L,h]
  simp only [and_true,filter_const,ite_true,hfilter] at hr
  rw [hr]
  have hsum : (∑ z∈forestAllowed H G p,
      (if z=x then forestMarkCount H G c (some z) i y else 0)*
        (forestLabelings H G s p).card) =
      ∑ z∈forestAllowed H G p, if z=x then forestMarkCount H G c (some z) i y*
        (forestLabelings H G s p).card else 0 := by
    apply sum_congr rfl
    intro z hz
    split <;> simp_all
  rw [hsum,Finset.sum_ite_eq']

end
end JSP960.CriticalQuery.FixedSample
