module

public import CriticalQueryTrueResidualForestActualLocalBudget
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section

def forestChildSites (c s : ForestShape) : ForestPosition c ↪ ForestPosition (.cons c s) :=
  ⟨fun x=>Sum.inr (Sum.inl x),fun _ _ h=>Sum.inl.inj (Sum.inr.inj h)⟩

def forestSiblingSites (c s : ForestShape) : ForestPosition s ↪ ForestPosition (.cons c s) :=
  ⟨fun x=>Sum.inr (Sum.inr x),fun _ _ h=>Sum.inr.inj (Sum.inr.inj h)⟩

theorem forest_chart_degree_mono {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph A) (H : SimpleGraph B) (f : A↪B) (h : ∀ i j,G.Adj i j → H.Adj (f i) (f j)) :
    ∀ i, G.degree i≤H.degree (f i) := by
  classical
  intro i
  rw [←card_neighborFinset_eq_degree,←card_neighborFinset_eq_degree]
  apply card_le_card_of_injOn f
  · intro j hj
    exact (mem_neighborFinset H (f i) (f j)).mpr (h _ _ ((mem_neighborFinset G i j).mp hj))
  · exact f.injective.injOn

theorem forest_child_width_le_degree (c s : ForestShape) :
    c.width≤(forestShapeGraph (.cons c s)).degree (.inl ()) := by
  classical
  let f := forestChildSites c s
  have hCard : ((univ : Finset (ForestPosition c)).filter (forestPosRoot c)).card=c.width := by
    have h := forest_root_pos_card c
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
    exact h
  erw [←hCard,←card_neighborFinset_eq_degree]
  apply card_le_card_of_injOn f
  · intro i hi
    exact (mem_neighborFinset _ _ _).mpr ((mem_filter.mp hi).2)
  · exact f.injective.injOn

/-- The recursive width governing local messages is never larger than
the maximum actual neighbor count or the number of components. -/
theorem forest_shape_width_from_degree (t : ForestShape) (d : ℕ)
    (hMax : ∀ i,(forestShapeGraph t).degree i≤d) : t.maxWidth≤max t.width d := by
  induction t with
  | nil => exact Nat.zero_le _
  | cons c s hc hs =>
    have hC : ∀ i,(forestShapeGraph c).degree i≤d := fun i=>
      (forest_chart_degree_mono (forestShapeGraph c) (forestShapeGraph (.cons c s))
        (forestChildSites c s) (fun _ _ h=>h) i).trans (hMax _)
    have hS : ∀ i,(forestShapeGraph s).degree i≤d := fun i=>
      (forest_chart_degree_mono (forestShapeGraph s) (forestShapeGraph (.cons c s))
        (forestSiblingSites c s) (fun _ _ h=>h) i).trans (hMax _)
    have hW := (forest_child_width_le_degree c s).trans (hMax _)
    change max ((ForestShape.cons c s).width) (max c.maxWidth s.maxWidth)≤_
    apply max_le (le_max_left _ _)
    apply max_le
    · exact (hc hC).trans (max_le (hW.trans (le_max_right _ _)) (le_max_right _ _))
    · exact (hs hS).trans (max_le ((Nat.le_succ _).trans (le_max_left _ _)) (le_max_right _ _))

end
end JSP960.CriticalQuery.Predictable

