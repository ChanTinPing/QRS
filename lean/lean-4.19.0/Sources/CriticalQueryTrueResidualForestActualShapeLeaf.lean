module

public import CriticalQueryTrueResidualForestActualLeafLabel
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section

/-- Every ordered forest admits a one-leaf enlargement at any old
vertex, preserving all old root marks and old adjacency. -/
theorem forest_shape_attach_leaf (t : ForestShape) (parent : ForestPosition t) :
    ∃ (u : ForestShape) (e : Unit ⊕ ForestPosition t ≃ ForestPosition u),
      (∀ i j,forestPosAdj u (e (.inr i)) (e (.inr j)) ↔ forestPosAdj t i j) ∧
      (∀ i,forestPosAdj u (e (.inl ())) (e (.inr i)) ↔ i=parent) ∧
      (∀ i,forestPosRoot u (e (.inr i)) ↔ forestPosRoot t i) ∧
      ¬forestPosRoot u (e (.inl ())) := by
  induction t with
  | nil => exact nomatch parent
  | cons c s hc hs =>
    rcases parent with ⟨⟩|(p|p)
    · refine ⟨.cons (.cons .nil c) s,forestLeafRootEquiv c s,?_,?_,?_,?_⟩
      · intro i j
        rcases i with ⟨⟩|(i|i) <;> rcases j with ⟨⟩|(j|j) <;> rfl
      · intro i
        rcases i with ⟨⟩|(i|i) <;>
          simp [forestLeafRootEquiv,Equiv.coe_fn_mk,forestPosAdj,forestPosRoot]
        exact congrArg Sum.inl (Subsingleton.elim _ _)
      · intro i
        rcases i with ⟨⟩|(i|i) <;> rfl
      · exact not_false
    · obtain ⟨u,e,hA,hNew,hR,hn⟩:=hc p
      refine ⟨.cons u s,forestLeafChildEquiv c s u e,?_,?_,?_,?_⟩
      · intro i j
        rcases i with ⟨⟩|(i|i) <;> rcases j with ⟨⟩|(j|j)
        all_goals first | rfl | exact hR _ | exact hA _ _
      · intro i
        rcases i with ⟨⟩|(i|i)
        · simpa [forestLeafChildEquiv,Equiv.coe_fn_mk,forestPosAdj,Sum.inr.injEq,Sum.inl.injEq] using hn
        · refine (hNew i).trans ⟨fun h=>h ▸ rfl,fun h=>Sum.inl.inj (Sum.inr.inj h)⟩
        · exact iff_of_false not_false (fun h=>Sum.inr_ne_inl (Sum.inr.inj h))
      · intro i
        rcases i with ⟨⟩|(i|i) <;> rfl
      · exact not_false
    · obtain ⟨u,e,hA,hNew,hR,hn⟩:=hs p
      refine ⟨.cons c u,forestLeafSiblingEquiv c s u e,?_,?_,?_,?_⟩
      · intro i j
        rcases i with ⟨⟩|(i|i) <;> rcases j with ⟨⟩|(j|j)
        all_goals first | rfl | exact hA _ _
      · intro i
        rcases i with ⟨⟩|(i|i)
        · exact iff_of_false not_false Sum.inl_ne_inr
        · exact iff_of_false not_false (fun h=>Sum.inl_ne_inr (Sum.inr.inj h))
        · exact (hNew i).trans ⟨fun h=>h ▸ rfl,fun h=>Sum.inr.inj (Sum.inr.inj h)⟩
      · intro i
        rcases i with ⟨⟩|(i|i)
        all_goals first | rfl | exact hR _
      · exact hn

def forestIsolatedEquiv (t : ForestShape) : Unit⊕ForestPosition t ≃ ForestPosition (.cons .nil t) where
  toFun
    | .inl x => .inl x
    | .inr x => .inr (.inr x)
  invFun
    | .inl x => .inl x
    | .inr (.inr x) => .inr x
    | .inr (.inl e) => nomatch e
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x|(e|x) <;> first | rfl | exact nomatch e

end
end JSP960.CriticalQuery.Predictable

