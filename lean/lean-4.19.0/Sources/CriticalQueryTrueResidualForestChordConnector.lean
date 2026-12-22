module

public import CriticalQueryTrueResidualForestChordActualEndpoint
public import CriticalQueryTrueResidualForestChordFullFactor
public import CriticalQueryTrueResidualForestChordNearBound
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

/-- A collapsed suppressed path acts by its entrywise endpoint transition,
even if the continuation is an arbitrary weight on the recipient label. -/
theorem forest_path_eval_expand (H : Finset X) (K : ℕ→X→X→ℝ) (f : X→ℝ)
    (j : ℕ) (x : X) (hx : x∈H) :
    forestPathEval H K f j x =
      ∑ y∈H,forestPathEval H K (forestPoint y) j x*f y := by
  classical
  induction j generalizing x with
  | zero =>
    simp only [forestPathEval,forestPoint,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,ite_eq_left hx]
  | succ j ih =>
    simp only [forestPathEval,forestKernelApply]
    have he : (∑ z∈H,K j x z*forestPathEval H K f j z)=
        ∑ z∈H,K j x z*(∑ y∈H,forestPathEval H K (forestPoint y) j z*f y) := by
      exact sum_congr rfl (fun z hz=>by rw [ih z hz])
    rw [he]
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    apply sum_congr rfl
    intro z hz
    ring

/-- Replace a single intervening path by an independent draw from the
recipient marginal, with entrywise relative control on every downstream
weight and on arbitrary rare events, including pinned endpoints. -/
theorem forest_path_bridge_weighted (H : Finset X) (K : ℕ→X→X→ℝ)
    (ν : X→ℝ) (j : ℕ) (x : X) (f : X→ℝ) (ε : ℝ)
    (hx : x∈H) (hν : ∀ y∈H,0<ν y) (hf : ∀ y∈H,0≤f y)
    (hK : ∀ y∈H,|forestPathEval H K (forestPoint y) j x/ν y-1|≤ε) :
    |forestPathEval H K f j x-forestExpect H ν f|≤ε*forestExpect H ν f := by
  rw [forest_path_eval_expand H K f j x hx]
  unfold forestExpect
  rw [←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy=>?_)
  let Q := forestPathEval H K (forestPoint y) j x
  have hE : Q*f y-ν y*f y=(Q/ν y-1)*(ν y*f y) := by
    field_simp [(hν y hy).ne']
  rw [hE,abs_mul,abs_of_nonneg (mul_nonneg (hν y hy).le (hf y hy)),←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK y hy) (hν y hy).le) (hf y hy)).trans_eq (mul_assoc _ _ _)

variable [Fintype X]

/-- Cancelling a long actual connector costs the relative rate, even after
an arbitrary nonnegative continuation selected on the recipient piece. -/
theorem forest_actual_connector_relative (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c : ForestShape) (b : ℕ) (i : ForestPosition (ForestTop c)) (s k : ℕ)
    (hk : s+k<(forestMarkSteps (ForestTop c) i).length)
    (hc : c.maxWidth≤b) (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (x : X) (hx : x∈H) (f : X→ℝ)
    (hf : ∀ y∈H,0≤f y) :
    let A := forestAdjMatrix G
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    let ν := forestAncestorMarginal H G (ForestTop c) none i (s+k)
    let K := fun j=>forestPhysicalAncestorKernel H G D (ForestTop c) i (s+(k-(j+1)))
    (∀ g : X→ℝ,forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) g)≤ω*forestL2 H w g) →
    |forestPathEval H K f k x-forestExpect H ν f|≤
      (2*(H.card:ℝ)*(4352*ω)^k)*forestExpect H ν f := by
  dsimp only
  intro hOp
  let ν := forestAncestorMarginal H G (ForestTop c) none i (s+k)
  let K := fun j=>forestPhysicalAncestorKernel H G D (ForestTop c) i (s+(k-(j+1)))
  change |forestPathEval H K f k x-forestExpect H ν f|≤_
  have hH := forest_allowed_nonempty_from_degree H G hd
  have hp : (forestAllowed H G none).Nonempty := by
    classical
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hN : 0<H.card)
    exact ⟨x,mem_filter.mpr ⟨hx,trivial⟩⟩
  have hS := forest_labelings_pos_of_allowed H G hH (ForestTop c) none hp
  have hZ : 0<∑ x∈H,forestHostDegree H (forestAdjMatrix G) x := by rw [hav]; positivity
  refine forest_path_bridge_weighted H K ν k x f _ hx ?_ hf ?_
  · intro y hy
    have hh : 0<forestHostStationary H (forestAdjMatrix G) y := div_pos (hd y hy) hZ
    have hn := (forest_mark_actual_marginal_ratio H G D c b
      (forestMarkAncestor (ForestTop c) i (s+k)) hc hD hN hd hav hS hdeg hbranch y hy).1
    exact (mul_pos (by norm_num : (0:ℝ)<3/4) hh).trans_le hn
  · intro y hy
    have hh := forest_actual_ancestor_endpoint_relative H G D c b i s k hk hc hD hN hd
      hav hdeg hbranch ω hω hω1 x y hx hy hOp
    change |forestPathEval H K (forestPoint y) k x /
      forestAncestorMarginal H G (ForestTop c) none i (s+(k-0)) y-1|≤_ at hh
    simpa only [Nat.sub_zero,ν] using hh

end
end JSP960.CriticalQuery.FixedSample

