module

public import CriticalQueryTrueResidualForestLabelingAtom
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
universe u
variable {X : Type u}

/-- Exact pushforward sum for all homomorphism assignments. The term may
depend on all coordinates, so nonedge restrictions can be inserted later. -/
theorem forest_labeling_sum_rec (H : Finset X) (G : SimpleGraph X) (c s : ForestShape)
    (p : Option X) (f : ForestLabeling X (.cons c s) → ℝ) :
    (∑ a ∈ forestLabelings H G (.cons c s) p,f a) =
      ∑ x ∈ forestAllowed H G p,∑ a ∈ forestLabelings H G c (some x),
        ∑ b ∈ forestLabelings H G s p,f (x,a,b) := by
  classical
  simp only [forestLabelings]
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro x hx
    rw [sum_map]
    exact Finset.sum_product _ _ (fun a : ForestLabeling X c × ForestLabeling X s => f (x,a))
  · intro a ha b hb hab
    simp only [Function.onFun]
    rw [disjoint_left]
    intro z hza hzb
    obtain ⟨u,hu,hea⟩ := mem_map.mp hza
    obtain ⟨v,hv,heb⟩ := mem_map.mp hzb
    exact hab (congrArg (fun z : ForestLabeling X (.cons c s)=>z.1) (hea.trans heb.symm))

theorem forest_labeling_bad_count_rec (H : Finset X) (G : SimpleGraph X) (c s : ForestShape)
    (p : Option X) (Bad : ForestLabeling X (.cons c s)→Prop) [dec : DecidablePred Bad] :
    (((forestLabelings H G (.cons c s) p).filter Bad).card:ℝ) =
      ∑ x ∈ forestAllowed H G p,∑ a ∈ forestLabelings H G c (some x),
        ∑ b ∈ forestLabelings H G s p,@ite ℝ (Bad (x,a,b)) (dec (x,a,b)) 1 0 := by
  classical
  rw [←forest_labeling_sum_rec H G c s p (fun a=>if Bad a then (1:ℝ) else 0)]
  rw [←sum_filter]
  simp

end
end JSP960.CriticalQuery.FixedSample
