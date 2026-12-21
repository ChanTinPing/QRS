module

public import CriticalQueryTrueResidualForestChordRerootDegree
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Every intermediate mark in the same physical hom tree is close to the
stationary host measure, under the uniform branch estimate at one extra
old offspring slot. This bound is independent of the tree's total size. -/
theorem forest_mark_actual_marginal_ratio (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c : ForestShape) (b : ℕ) (i : ForestPosition (ForestTop c))
    (hc : c.maxWidth≤b)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hS : 0<(forestLabelings H G (ForestTop c) none).card)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (x : X) (hx : x∈H) :
    let w := forestHostStationary H (forestAdjMatrix G) x
    (3/4:ℝ)*w ≤ forestMarkProb H G (ForestTop c) none i x ∧
    forestMarkProb H G (ForestTop c) none i x ≤ (5/4:ℝ)*w := by
  classical
  obtain ⟨c',E,hE,hmark⟩ := forest_mark_reroot c i
  have hT := forest_hom_reroot_total_count H G _ _ E hE i
  obtain hWidth := forest_top_reroot_width c c' b E hE hc
  let A := forestAdjMatrix G
  let B := forestBranchPsi H (forestHostStationary H A) (forestHostTransition H A) (forestHostField H A D) c'
  let u := fun _ : X=>1/(H.card:ℝ)
  let M := forestExpect H u B
  have hM : (31/32:ℝ)≤M ∧ M≤33/32 := by
    have h' : ∑ x∈H,u x=1 := by simp [u,hN.ne', mul_inv_cancel₀]
    have h0 : ∀ x∈H,0≤u x := fun x hx=>by positivity
    have hl : (∑ x∈H,u x*(31/32:ℝ))≤M := by
      refine sum_le_sum (fun y hy=>mul_le_mul_of_nonneg_left ?_ (h0 y hy))
      have H := (abs_le.mp (hbranch c' hWidth y hy)).1
      change -(1/32:ℝ) ≤ B y-1 at H
      linarith
    have hh : M≤∑ x∈H,u x*(33/32:ℝ) := by
      refine sum_le_sum (fun y hy=>mul_le_mul_of_nonneg_left ?_ (h0 y hy))
      have H := (abs_le.mp (hbranch c' hWidth y hy)).2
      change B y-1 ≤ (1/32:ℝ) at H
      linarith
    rw [←sum_mul,h',one_mul] at hl hh
    exact ⟨hl,hh⟩
  have hr := forest_hom_reroot_count H G _ _ E hE i x
  rw [hmark] at hr
  have hr' : (H.card:ℝ)*forestMarkProb H G (ForestTop c) none i x=B x/M := by
    unfold forestMarkProb forestMarkCount
    rw [hr,hT]
    exact forest_actual_root_density H G D c' .nil hD hN hd hav (hT ▸ hS) x hx
  have hw : (H.card:ℝ)*forestHostStationary H A x=forestHostDegree H A x/D := by
    unfold forestHostStationary
    rw [hav]
    field_simp [hN.ne']
    ring
  have hB := abs_le.mp (hbranch c' hWidth x hx)
  change -(1/32:ℝ)≤B x-1 ∧ B x-1≤1/32 at hB
  have hF : (31/33:ℝ)≤B x/M ∧ B x/M≤33/31 := by
    constructor
    · apply (le_div_iff₀ (by linarith [hM.1])).mpr
      linarith [hM.2,hB.1]
    · apply (div_le_iff₀ (by linarith [hM.1])).mpr
      linarith [hM.1,hB.2]
  have hR := abs_le.mp (hdeg x hx)
  change -(1/32:ℝ)≤forestHostDegree H A x / D-1 ∧ forestHostDegree H A x/D-1≤1/32 at hR
  dsimp only
  constructor <;> apply (mul_le_mul_left hN).mp
  · rw [hr',←mul_left_comm,hw]
    linarith [hF.1,hR.2]
  · rw [hr',←mul_left_comm,hw]
    linarith [hF.2,hR.1]

end
end JSP960.CriticalQuery.FixedSample
