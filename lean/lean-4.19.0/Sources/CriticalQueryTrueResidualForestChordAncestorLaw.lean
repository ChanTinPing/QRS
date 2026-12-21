module

public import CriticalQueryTrueResidualForestChordPathPush
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

theorem forest_mark_sum_one (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (p : Option X) (i : ForestPosition t) (hp : 0<(forestLabelings H G t p).card) :
    ∑ y∈H,forestMarkProb H G t p i y=1 := by
  classical
  have he := sum_card_fiberwise_eq_card_filter (forestLabelings H G t p) H
    (fun a=>forestPosLabel t a i)
  have hE : ((forestLabelings H G t p).filter (fun a=>forestPosLabel t a i∈H))=
      forestLabelings H G t p := by
    apply filter_eq_self.mpr
    intro a ha
    exact (forest_hom_labeling_position_iff H G t p a).mp ha |>.1 i
  rw [hE] at he
  unfold forestMarkProb forestMarkCount
  rw [←sum_div,←Nat.cast_sum,he]
  exact div_self (by exact_mod_cast hp.ne')

omit [DecidableEq X] in
theorem forest_mark_step_width (t : ForestShape) (i : ForestPosition t)
    (c : ForestShape) (hc : c∈forestMarkSteps t i) : c.maxWidth≤t.maxWidth := by
  induction t with
  | nil => exact nomatch i
  | cons a s ha hs =>
    rcases i with u|(i|i)
    · have h : c=a := List.mem_singleton.mp hc
      rw [h,ForestShape.maxWidth]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    · rcases List.mem_cons.mp hc with h|h
      · rw [h,ForestShape.maxWidth]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [ForestShape.maxWidth]
        exact (ha i h).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [ForestShape.maxWidth]
      exact (hs i hc).trans ((le_max_right _ _).trans (le_max_right _ _))

def forestAncestorMarginal (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (p : Option X) (i : ForestPosition t) (k : ℕ) (x : X) : ℝ :=
  forestMarkProb H G t p (forestMarkAncestor t i k) x

omit [DecidableEq X] in
def forestAncestorBranch (t : ForestShape) (i : ForestPosition t) (k : ℕ) : ForestShape :=
  ((forestMarkSteps t i)[k+1]?).getD .nil

theorem forest_ancestor_branch_get (t : ForestShape) (i : ForestPosition t) (k : ℕ)
    (hk : k+1<(forestMarkSteps t i).length) :
    forestAncestorBranch t i k=(forestMarkSteps t i)[k+1] := by
  simp [forestAncestorBranch,List.getElem?_eq_getElem hk]

theorem forest_ancestor_push_exact (H : Finset X) (G : SimpleGraph X)
    (hH : ∀ x∈H, (forestAllowed H G (some x)).Nonempty)
    (t : ForestShape) (p : Option X) (hp : (forestAllowed H G p).Nonempty)
    (i : ForestPosition t) (k : ℕ) (y : X) (hk : k+1<(forestMarkSteps t i).length) :
    forestAncestorMarginal H G t p i (k+1) y =
      ∑ x∈H, forestAncestorMarginal H G t p i k x *
        forestRawMarkRow H G (forestAncestorBranch t i k) (some x) y := by
  unfold forestAncestorMarginal
  apply forest_mark_ancestor_actual_push H G hH t p hp i k y
  rw [forest_ancestor_branch_get t i k hk]
  exact List.take_succ_eq_append_getElem hk

end
end JSP960.CriticalQuery.FixedSample
