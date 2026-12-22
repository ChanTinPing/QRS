module

public import CriticalQueryTrueResidualForestChordForestSplit
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Uniform marking estimates apply verbatim to every component of a true
forest; the unused independent factors cancel in the denominator. -/
theorem forest_forest_marginal_ratio (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (t : ForestShape) (b : ℕ) (hWidth : t.maxWidth≤b)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (x : X) (hx : x∈H) (i : ForestPosition t) :
    let w := forestHostStationary H (forestAdjMatrix G) x
    (3/4:ℝ)*w ≤ forestMarkProb H G t none i x ∧
    forestMarkProb H G t none i x ≤ (5/4:ℝ)*w := by
  have hP := forest_allowed_nonempty_from_degree H G hd
  have hnone : (forestAllowed H G none).Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hN : 0<H.card)
    exact ⟨x,mem_filter.mpr ⟨hx,trivial⟩⟩
  induction t with
  | nil => exact nomatch i
  | cons c s ic ih =>
    have hc := (max_le_iff.mp (max_le_iff.mp hWidth).2).1
    have hs := (max_le_iff.mp (max_le_iff.mp hWidth).2).2
    have hC := forest_labelings_pos_of_allowed H G hP (ForestTop c) none hnone
    have hS := forest_labelings_pos_of_allowed H G hP s none hnone
    obtain ⟨h₁,h₂,h₃⟩ := forest_split_component_mark H G c s none x hC hS
    rcases i with a|i
    · dsimp only
      rw [h₁ a]
      exact forest_mark_actual_marginal_ratio H G D c b (.inl a) hc hD hN hd hav hC hdeg hbranch x hx
    · rcases i with a|i
      · dsimp only
        rw [h₂ a]
        exact forest_mark_actual_marginal_ratio H G D c b (.inr (.inl a)) hc hD hN hd hav hC hdeg hbranch x hx
      · dsimp only
        rw [h₃ i]
        exact ih hs i
end
end JSP960.CriticalQuery.FixedSample

