module

public import CriticalQueryTrueResidualForestActualLocalShapeWidth
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section

def forestTopIndex : (t : ForestShape)→ForestPosition t→ℕ
  | .nil, i => nomatch i
  | .cons _ _, .inl _ => 0
  | .cons _ _, .inr (.inl _) => 0
  | .cons _ s, .inr (.inr i) => 1+forestTopIndex s i

theorem forest_top_index_adj (t : ForestShape) :
    ∀ i j,forestPosAdj t i j→forestTopIndex t i=forestTopIndex t j := by
  induction t with
  | nil => intro i; exact nomatch i
  | cons c s hc hs =>
    intro i j h
    rcases i with i|(i|i) <;> rcases j with j|(j|j)
    all_goals try rfl
    all_goals try exact False.elim h
    exact congrArg (fun n=>1+n) (hs i j h)

theorem forest_top_index_reachable (t : ForestShape) (x y : ForestPosition t)
    (h : (forestShapeGraph t).Reachable x y) : forestTopIndex t x=forestTopIndex t y := by
  obtain ⟨w⟩:=h
  induction w with
  | nil => rfl
  | cons adj path ih =>
    exact (forest_top_index_adj t _ _ adj).trans ih

theorem forest_top_index_inj_on_roots (t : ForestShape) :
    ∀ i j,forestPosRoot t i→forestPosRoot t j→forestTopIndex t i=forestTopIndex t j→i=j := by
  induction t with
  | nil => intro i; exact nomatch i
  | cons c s hc hs =>
    intro i j hi hj he
    rcases i with ⟨⟩|(i|i) <;> rcases j with ⟨⟩|(j|j)
    all_goals try rfl
    all_goals try exact False.elim hi
    all_goals try exact False.elim hj
    all_goals simp only [forestTopIndex] at he
    · omega
    · omega
    · exact congrArg (fun x=>Sum.inr (Sum.inr x)) (hs _ _ hi hj (by omega))

theorem forest_distinct_roots_not_connected (t : ForestShape) :
    ∀ i j,forestPosRoot t i→forestPosRoot t j→(forestShapeGraph t).Reachable i j→i=j :=
  fun i j hi hj h=>forest_top_index_inj_on_roots t i j hi hj (forest_top_index_reachable t i j h)

/-- If every vertex of a local forest lies in the component of one of two
specified vertices, the width of its top-level chart is at most two. -/
theorem forest_chart_top_width_two (t : ForestShape) (a b : ForestPosition t)
    (hC : ∀ i,(forestShapeGraph t).Reachable i a ∨ (forestShapeGraph t).Reachable i b) :
    t.width≤2 := by
  classical
  let R := (univ : Finset (ForestPosition t)).filter (forestPosRoot t)
  let f := fun i=>if (forestShapeGraph t).Reachable i a then true else false
  have hR : R.card=t.width := by
    have h := forest_root_pos_card t
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
    exact h
  have hI : Set.InjOn f R := by
    intro i hi j hj he
    apply forest_distinct_roots_not_connected t i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    by_cases h₁ : (forestShapeGraph t).Reachable i a <;>
      by_cases h₂ : (forestShapeGraph t).Reachable j a
    · exact h₁.trans h₂.symm
    · simp [f,h₁,h₂] at he
    · simp [f,h₁,h₂] at he
    · exact ((hC i).resolve_left h₁).trans ((hC j).resolve_left h₂).symm
  rw [←hR]
  exact (card_image_of_injOn hI).symm.trans_le (card_le_univ (R.image f))

end
end JSP960.CriticalQuery.Predictable

