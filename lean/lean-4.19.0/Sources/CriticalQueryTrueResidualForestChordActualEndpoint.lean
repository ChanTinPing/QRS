module

public import CriticalQueryTrueResidualForestChordAncestorMix
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

/-- Finite version of the relative endpoint inequality. Only actual path
steps are queried, and padding past the last step is a constant-row reset. -/
theorem forest_path_endpoint_relative_prefix (H : Finset X) (μ : ℕ→X→ℝ) (K : ℕ→X→X→ℝ)
    (ω m : ℝ) (hω : 0≤ω) (hm : 0<m) (k : ℕ)
    (hw : ∀ j≤k,∀ x∈H,0≤μ j x) (hw1 : ∀ j≤k,∑ x∈H,μ j x=1)
    (hr : ∀ j<k,∀ x∈H,∑ y∈H,K j x y=1)
    (hK : ∀ j<k,∀ g,forestExpect H (μ j) g=0 →
      forestExpect H (μ (j+1)) (forestKernelApply H (K j) g)=0 ∧
      forestL2 H (μ (j+1)) (forestKernelApply H (K j) g)≤ω*forestL2 H (μ j) g)
    (x y : X) (hx : x∈H) (hy : y∈H)
    (hx0 : m≤μ k x) (hy0 : m≤μ 0 y) :
    |forestPathEval H K (forestPoint y) k x/μ 0 y-1|≤ω^k/m := by
  let U : ℕ→X→ℝ := fun j=>μ (min k j)
  let L : ℕ→X→X→ℝ := fun j x y=>if j<k then K j x y else μ k y
  have hU : ∀ j≤k,U j=μ j := fun j hj=>by dsimp [U]; rw [min_eq_right hj]
  have hL : ∀ j<k,L j=K j := fun j hj=>by funext x y; simp [L,hj]
  have he : ∀ j≤k,forestPathEval H L (forestPoint y) j=forestPathEval H K (forestPoint y) j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [forestPathEval,forestPathEval,ih (by omega),hL j (by omega)]
  have hf : ∀ j g,forestExpect H (U j) g=0 →
      forestExpect H (U (j+1)) (forestKernelApply H (L j) g)=0 ∧
      forestL2 H (U (j+1)) (forestKernelApply H (L j) g)≤ω*forestL2 H (U j) g := by
    intro j g hg
    by_cases hj : j<k
    · rw [hU j hj.le] at hg
      rw [hU j hj.le,hU (j+1) (by omega),hL j hj]
      exact hK j hj g hg
    · have hmin : ∀ n≥k,U n=μ k := fun n hn=>by dsimp [U]; rw [min_eq_left hn]
      rw [hmin j (by omega)] at hg
      have hzero : forestKernelApply H (L j) g=0 := by
        funext a
        unfold forestKernelApply L
        simp only [ite_eq_right hj]
        exact hg
      simp [hzero,forestExpect,forestL2,mul_nonneg hω (Real.sqrt_nonneg _)]
  have hh := forest_path_endpoint_relative H U L ω m hω hm
    (fun j a ha=>hw _ (min_le_left _ _) a ha) (fun j=>hw1 _ (min_le_left _ _))
    (fun j a ha=>by by_cases hj : j<k
                    · rw [hL j hj]; exact hr j hj a ha
                    · simpa [L,hj] using hw1 k le_rfl)
    hf k x y hx hy (by simpa only [hU k le_rfl] using hx0) (by simpa only [hU 0 (Nat.zero_le _)] using hy0)
  simpa only [he k le_rfl,hU 0 (Nat.zero_le _)] using hh

end
end JSP960.CriticalQuery.FixedSample
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Pointwise relative separator for any fixed contiguous part of a
literal marked path in the actual homogeneous forest embedding. -/
theorem forest_actual_ancestor_endpoint_relative (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c : ForestShape) (b : ℕ) (i : ForestPosition (ForestTop c)) (s k : ℕ)
    (hk : s+k<(forestMarkSteps (ForestTop c) i).length)
    (hc : c.maxWidth≤b) (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (x y : X) (hx : x∈H) (hy : y∈H) :
    let A := forestAdjMatrix G
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    let μ := fun j=>forestAncestorMarginal H G (ForestTop c) none i (s+(k-j))
    let K := fun j=>forestPhysicalAncestorKernel H G D (ForestTop c) i (s+(k-(j+1)))
    (∀ g : X→ℝ,forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) g)≤ω*forestL2 H w g) →
    |forestPathEval H K (forestPoint y) k x/μ 0 y-1|≤2*(H.card:ℝ)*(4352*ω)^k := by
  dsimp only
  intro hOp
  let A := forestAdjMatrix G
  let w := forestHostStationary H A
  let P := forestHostTransition H A
  let μ := fun j=>forestAncestorMarginal H G (ForestTop c) none i (s+(k-j))
  let K := fun j=>forestPhysicalAncestorKernel H G D (ForestTop c) i (s+(k-(j+1)))
  have hH := forest_allowed_nonempty_from_degree H G hd
  have hp : (forestAllowed H G none).Nonempty := by
    classical
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hN : 0<H.card)
    exact ⟨x,mem_filter.mpr ⟨hx,trivial⟩⟩
  have hS := forest_labelings_pos_of_allowed H G hH (ForestTop c) none hp
  have hPos : ∀ j (z : X),z∈H → 1/(2*(H.card:ℝ))≤μ j z := by
    intro j z hz
    have h := (forest_mark_actual_marginal_ratio H G D c b
      (forestMarkAncestor (ForestTop c) i (s+(k-j))) hc hD hN hd hav hS hdeg hbranch z hz).1
    change (3/4:ℝ)*w z≤μ j z at h
    apply le_trans _ h
    unfold w forestHostStationary
    rw [hav]
    have he : (3/4:ℝ)*(forestHostDegree H A z/((H.card:ℝ)*D))=
        ((3/4:ℝ)*(forestHostDegree H A z/D))/(H.card:ℝ) := by
      field_simp [hN.ne',hD.ne']
    rw [he]
    have hN0 := hN.ne'
    have hf : (1:ℝ)/(2*(H.card:ℝ))=(1/2)/(H.card:ℝ) := by field_simp
    rw [hf]
    apply div_le_div_of_nonneg_right _ hN.le
    have hh := (abs_le.mp (hdeg z hz)).1
    change -(1/32:ℝ) ≤ forestHostDegree H A z/D-1 at hh
    linarith
  have hRow : ∀ j<k,∀ z∈H,∑ y∈H,K j z y=1 := by
    intro j hj z hz
    have hj' : s+(k-(j+1))+1<(forestMarkSteps (ForestTop c) i).length := by omega
    let d := forestAncestorBranch (ForestTop c) i (s+(k-(j+1)))
    have hd' : d.maxWidth≤b+1 := by
      have h := forest_mark_step_width (ForestTop c) i d (by
        rw [show d=forestAncestorBranch (ForestTop c) i (s+(k-(j+1))) from rfl,
          forest_ancestor_branch_get _ _ _ hj']
        exact List.getElem_mem hj')
      change d.maxWidth≤max 1 (max c.maxWidth 0) at h
      omega
    let C := forestPhysicalAncestorTilt H G D (ForestTop c) i (s+(k-(j+1)))
    have hP : ∀ x∈H,∀ y∈H,0≤P x y := by
      intro x hx y hy
      apply div_nonneg _ (hd x hx).le
      unfold A forestAdjMatrix
      split <;> norm_num
    have hC : ∀ x∈H,1/2≤C x := by
      intro x hx
      have hh := (abs_le.mp (hbranch d hd' x hx)).1
      change -(1/32:ℝ)≤C x-1 at hh
      linarith
    have hf := forest_kernel_tilt_floor H P C hP
      (fun x hx=>forest_host_transition_sum H A x (hd x hx).ne') hC z hz
    change ∑ y∈H,forestTiltedKernel H P C z y=1
    exact forest_tilted_kernel_row H P C z (by linarith)
  have hCt : ∀ j<k,∀ g,forestExpect H (μ j) g=0 →
      forestExpect H (μ (j+1)) (forestKernelApply H (K j) g)=0 ∧
      forestL2 H (μ (j+1)) (forestKernelApply H (K j) g)≤(4352*ω)*forestL2 H (μ j) g := by
    intro j hj g hg
    have hj' : s+(k-(j+1))+1<(forestMarkSteps (ForestTop c) i).length := by omega
    have hInd : s+(k-(j+1))+1=s+(k-j) := by omega
    have h := forest_actual_ancestor_contract H G D c b i (s+(k-(j+1))) hj' hc hD hN hd hav hdeg hbranch
        ω hω hω1 g hOp
    rw [hInd] at h
    exact h hg
  have hm : 0<(1:ℝ)/(2*(H.card:ℝ)) := by positivity
  have HH := forest_path_endpoint_relative_prefix H μ K (4352*ω) (1/(2*(H.card:ℝ))) (by positivity) hm k
    (fun j hj z hz=>hm.le.trans (hPos j z hz))
    (fun j hj=>forest_mark_sum_one H G _ none _ hS) hRow hCt x y hx hy (hPos k x hx) (hPos 0 y hy)
  change |forestPathEval H K (forestPoint y) k x/μ 0 y-1|≤_
  rw [div_div_eq_mul_div,div_one,mul_comm] at HH
  exact HH

end
end JSP960.CriticalQuery.FixedSample

