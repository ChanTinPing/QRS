module

public import ZigzagForcedContactWindow
public import ZigzagActualCubeAvoidance
@[expose] public section

/-! Removing the arbitrary label order from the retained covariance
sum, and assigning zero to pairs with no shared free coordinate. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem symmetric_predecessors {I : Type} [LinearOrder I] (T : Finset I) (f : I → I → ℝ)
    (symm : ∀ i j, f i j = f j i) :
    (∑ i ∈ T, ∑ j ∈ cubePredecessors T i, f i j) =
      (∑ i ∈ T, ∑ j ∈ T.erase i, f i j)/2 := by
  let L := ∑ i ∈ T, ∑ j ∈ T, if j < i then f i j else 0
  let U := ∑ i ∈ T, ∑ j ∈ T, if i < j then f i j else 0
  have u : U = L := by
    unfold U L
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symm i j]
  have split : (∑ i ∈ T, ∑ j ∈ T.erase i, f i j) = L+U := by
    simp only [L,U,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← filter_ne']
    simp only [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with lt|rfl|lt
    · simp [lt,lt.ne',not_lt_of_ge lt.le]
    · simp
    · simp [lt,lt.ne,not_lt_of_ge lt.le]
  rw [split,u]
  unfold cubePredecessors
  simp only [sum_filter]
  change L = (L+L)/2
  ring

variable {n b : ℕ}

theorem taggedCovariance_comm (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ) (s t : Label n b) :
    taggedCovariance R θ z s t = taggedCovariance R θ z t s := by
  unfold taggedCovariance taggedPair
  rw [union_comm (inside s.val),mul_comm (z s),mul_comm (taggedMarginal R θ z s)]

theorem taggedCovariance_off_cube (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (s t : Label n b) (dis : Disjoint (taggedCubeSupport R {t}) (taggedCubeSupport R {s})) :
    taggedCovariance R θ z s t = 0 := by
  apply taggedCovariance_disjoint
  refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
  obtain ⟨h,hn⟩ := mem_sdiff.mp he
  have mk (u : Label n b) (hu : e ∈ inside u.val) :
      Sum.inl e ∈ taggedCubeSupport R {u} := by
    unfold taggedCubeSupport
    rw [singleton_biUnion]
    exact mem_union_left _ (mem_image.mpr ⟨e,mem_sdiff.mpr ⟨hu,hn⟩,rfl⟩)
  exact disjoint_left.mp dis (mk t (mem_inter.mp h).2) (mk s (mem_inter.mp h).1)

theorem taggedCovariance_sum_symm [LinearOrder (Label n b)] (R : ER.Edges n) (θ : EdgeField n)
    (z : Label n b → ℝ) (T : Finset (Label n b)) :
    (∑ s ∈ T, ∑ t ∈ taggedEarlier R T s, taggedCovariance R θ z s t) =
      (∑ s ∈ T, ∑ t ∈ @Finset.erase (Label n b) (LinearOrder.toDecidableEq) T s,
        taggedCovariance R θ z s t)/2 := by
  refine (sum_congr rfl (fun s _ => ?_)).trans (symmetric_predecessors T _ (taggedCovariance_comm R θ z))
  unfold taggedEarlier cubeEarlierNeighbors
  rw [sum_filter]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with h
  · exact (taggedCovariance_off_cube R θ z s t h).symm
  · rfl

end Response.Zigzag.Replica.FibreRepair
