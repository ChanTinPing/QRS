module

public import CriticalQueryTrueResidualForestChordAncestorLaw
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def forestPhysicalAncestorTilt (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (t : ForestShape) (i : ForestPosition t) (k : ℕ) : X→ℝ :=
  let A := forestAdjMatrix G
  forestBranchPsi H (forestHostStationary H A) (forestHostTransition H A)
    (forestHostField H A D) (forestAncestorBranch t i k)

def forestPhysicalAncestorKernel (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (t : ForestShape) (i : ForestPosition t) (k : ℕ) : X→X→ℝ :=
  forestTiltedKernel H (forestHostTransition H (forestAdjMatrix G))
    (forestPhysicalAncestorTilt H G D t i k)

omit [Fintype X] [DecidableEq X] in
theorem forest_allowed_nonempty_from_degree (H : Finset X) (G : SimpleGraph X)
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x) :
    ∀ x∈H,(forestAllowed H G (some x)).Nonempty := by
  classical
  intro x hx
  by_contra hc
  rw [not_nonempty_iff_eq_empty] at hc
  have hz : forestHostDegree H (forestAdjMatrix G) x=0 := by
    unfold forestHostDegree
    apply sum_eq_zero
    intro y hy
    have h : ¬G.Adj x y := by
      intro h
      have hj : y∈forestAllowed H G (some x) := mem_filter.mpr ⟨hy,h⟩
      simp [hc] at hj
    simp [forestAdjMatrix,h]
  exact (hd x hx).ne' hz

omit [Fintype X] in
theorem forest_real_ancestor_push (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (t : ForestShape) (p : Option X) (hp : (forestAllowed H G p).Nonempty)
    (i : ForestPosition t) (k : ℕ) (y : X) (hy : y∈H)
    (hk : k+1<(forestMarkSteps t i).length)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D) :
    forestAncestorMarginal H G t p i (k+1) y =
      ∑ x∈H,forestAncestorMarginal H G t p i k x*forestPhysicalAncestorKernel H G D t i k x y := by
  have hH := forest_allowed_nonempty_from_degree H G hd
  rw [forest_ancestor_push_exact H G hH t p hp i k y hk]
  apply sum_congr rfl
  intro x hx
  congr 1
  let c := forestAncestorBranch t i k
  have hh := forest_labelings_pos_of_allowed H G hH (.cons c .nil) (some x) (hH x hx)
  have h := forest_mark_actual_tilted_step H G D c .nil x y hx hy hD hN hd hav hh
  have he := (forest_mark_actual_path H G hH (.cons c .nil) (some x) (.inl ()) y (hH x hx))
  rw [show forestMarkSteps (.cons c .nil) (.inl ())=[c] from rfl,forestRawMarkEval] at he
  exact he.symm.trans h

/-- Exact one-step centered contraction between successive true marks in
the same relabelled host homomorphism tree, at the physical tilted kernel. -/
theorem forest_actual_ancestor_contract (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c : ForestShape) (b : ℕ) (i : ForestPosition (ForestTop c))
    (k : ℕ) (hk : k+1<(forestMarkSteps (ForestTop c) i).length)
    (hc : c.maxWidth≤b) (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (v : X→ℝ) :
    let A := forestAdjMatrix G
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    let μ := forestAncestorMarginal H G (ForestTop c) none i k
    let ν := forestAncestorMarginal H G (ForestTop c) none i (k+1)
    let K := forestPhysicalAncestorKernel H G D (ForestTop c) i k
    (∀ g : X→ℝ,forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) g)≤ω*forestL2 H w g) →
    forestExpect H ν v=0 →
    forestExpect H μ (forestKernelApply H K v)=0 ∧
    forestL2 H μ (forestKernelApply H K v)≤4352*ω*forestL2 H ν v := by
  dsimp only
  intro hOp hv
  let A := forestAdjMatrix G
  let w := forestHostStationary H A
  let P := forestHostTransition H A
  let d := forestAncestorBranch (ForestTop c) i k
  let C := forestPhysicalAncestorTilt H G D (ForestTop c) i k
  let μ := forestAncestorMarginal H G (ForestTop c) none i k
  let ν := forestAncestorMarginal H G (ForestTop c) none i (k+1)
  have hp : (forestAllowed H G none).Nonempty := by
    classical
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hN : 0<H.card)
    exact ⟨x,mem_filter.mpr ⟨hx,trivial⟩⟩
  have hS := forest_labelings_pos_of_allowed H G (forest_allowed_nonempty_from_degree H G hd) (ForestTop c) none hp
  have hZ : 0<∑ x∈H,forestHostDegree H A x := by rw [hav]; positivity
  have hP : ∀ x∈H,∀ y∈H,0≤P x y := by
    intro x hx y hy
    apply div_nonneg _ (hd x hx).le
    unfold A forestAdjMatrix
    split <;> norm_num
  have hDB := forest_host_detailed_balance H A (fun x hx y hy=>by
    unfold A forestAdjMatrix
    rw [G.adj_comm]) (fun x hx=>(hd x hx).ne')
  have hd' : d.maxWidth≤b+1 := by
    have h := forest_mark_step_width (ForestTop c) i d (by
      rw [show d=forestAncestorBranch (ForestTop c) i k from rfl,forest_ancestor_branch_get _ _ _ hk]
      exact List.getElem_mem hk)
    change d.maxWidth≤max 1 (max c.maxWidth 0) at h
    omega
  have hC : ∀ x∈H,(3/4:ℝ)≤C x ∧ C x≤5/4 := by
    intro x hx
    have hh := abs_le.mp (hbranch d hd' x hx)
    change -(1/32:ℝ)≤C x-1 ∧ C x-1≤1/32 at hh
    constructor <;> linarith [hh.1,hh.2]
  change forestExpect H μ (forestKernelApply H (forestTiltedKernel H P C) v)=0 ∧
    forestL2 H μ (forestKernelApply H (forestTiltedKernel H P C) v)≤4352*ω*forestL2 H ν v
  exact forest_chord_actual_step_mix H w μ ν P C v ω hω hω1
    (fun x hx=>div_pos (hd x hx) hZ) (forest_host_stationary_sum H A hZ.ne')
    (forest_mark_sum_one H G _ none _ hS)
    (forest_mark_actual_marginal_ratio H G D c b _ hc hD hN hd hav hS hdeg hbranch)
    hP (fun x hx=>forest_host_transition_sum H A x (hd x hx).ne')
    (fun x hx y hy=>hDB x y hx hy) hC
    (fun y hy=>forest_real_ancestor_push H G D _ none hp i k y hy hk hD hN hd hav)
    hOp hv

end
end JSP960.CriticalQuery.FixedSample
