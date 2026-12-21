module

public import CriticalQueryTrueResidualForestChordPairRootsPack
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I X : Type*} [DecidableEq I] [Fintype X] [DecidableEq X]

/-- A single contamination witness in the actual original uniform-hom
law: recompress after adding the interfering neighbor, then use strong
old spacing to recover pairwise independence before paying the alias. -/
theorem forest_actual_hom_alias_bound (H : Finset X) (G : SimpleGraph X)
    (c : ForestShape) (bnd L R : ℕ) (hc : c.maxWidth≤bnd)
    (M N : Finset (ForestPosition (ForestTop c))) (b z : ForestPosition (ForestTop c))
    (hb : b∈M) (hz : z∈forestTemplateNeighbors (ForestTop c) b)
    (hFar : ∀ i∈M,∀ j∈M,i≠j →
      j∉forestStepBall (forestTemplateNeighbors (ForestTop c)) i R)
    (hR : 1+4*N.card*L≤R) (hNsub : N⊆insert z (M.erase b))
    (J : List I) (hJ : J.Nodup) (tag : I) (hTag : tag∈J)
    (i j : I→ForestPosition (ForestTop c))
    (hSlots : ∀ x∈J,∀ s,forestPairSlots i j x s∈N)
    (hDistinct : ∀ x∈J,∀ s,∀ y∈J,∀ t,(x,s)≠(y,t) →
      forestPairSlots i j x s≠forestPairSlots i j y t)
    (p atom D : ℝ) (hp : 0≤p) (ha : 0≤atom) (hD : 0<D) (hH : 0<(H.card:ℝ))
    (hPos : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hBranch : ∀ t,t.maxWidth≤bnd+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) t x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1)
    (hSmall : 2*(H.card:ℝ)*(4352*ω)^L≤1)
    (hSpec : let A := forestAdjMatrix G
      let π := forestHostStationary H A
      let P := forestHostTransition H A
      ∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g)
    (hAtom : ∀ y∈H,forestMarkProb H G (ForestTop c) none (j tag) y≤atom)
    (hEdge : let μ := fun k=>forestMarkProb H G (ForestTop c) none k
      ∀ x∈J,x≠tag → (∑ y∈H,∑ z∈H,μ (i x) y*μ (j x) z*forestAdjMatrix G y z)≤p) :
    let K := fun x y z=>if x=tag then (if y=z then (1:ℝ) else 0) else forestAdjMatrix G y z
    forestHomTestMass H G (ForestTop c) (fun g=>(J.map (fun x=>K x (g (i x)) (g (j x)))).prod) ≤
      (1+2*(H.card:ℝ)*(4352*ω)^L)^(2*N.card)*(atom*p^(J.length-1)) := by
  classical
  dsimp only
  let t := ForestTop c
  let K := fun x y z=>if x=tag then (if y=z then (1:ℝ) else 0) else forestAdjMatrix G y z
  let Q := fun g : ForestPosition t→X=>(J.map (fun x=>K x (g (i x)) (g (j x)))).prod
  let μ := fun k=>forestMarkProb H G t none k
  have hne : H.Nonempty := card_pos.mp (by exact_mod_cast hH)
  have hAllow := forest_allowed_nonempty_from_degree H G hPos
  obtain ⟨C,T,w,hNT,hCard,hC,hTrace,hProj⟩:=forest_hom_test_projection H G t N hne hAllow
  let Z := forestChartAllLong C T w L
  let B := C.cut Z μ
  obtain ⟨x₀,hx₀⟩ := hne
  let f : ForestPosition t→X := fun _=>x₀
  have hf : ∀ i,f i∈H := fun _=>hx₀
  have hSupp : ∀ g g' : ForestPosition t→X,(∀ v∈N,g v=g' v) → Q g=Q g' := by
    intro g g' he
    unfold Q
    congr 1
    apply List.map_congr_left
    intro x hx
    have hi' : g (i x)=g' (i x) := he _ (hSlots x hx false)
    have hj' : g (j x)=g' (j x) := he _ (hSlots x hx true)
    rw [hi',hj']
  have hNN : ∀ g : ForestPosition t→X,0≤Q g := by
    intro g
    unfold Q
    rw [show (J.map (fun x=>K x (g (i x)) (g (j x)))).prod=
      ∏ x∈J.toFinset,K x (g (i x)) (g (j x)) from (List.prod_toFinset _ hJ).symm]
    apply prod_nonneg
    intro x hx
    unfold K forestAdjMatrix
    split <;> split <;> norm_num
  have hOp := forest_actual_cut_integral_relative H G D c bnd L hc T Z C w hC hTrace
      (forest_chart_all_long_on C T w L) hD hH hPos hav hdeg hBranch ω hω hω1 hω' hSmall
      Q T.toList T.nodup_toList (fun g _=>hNN g) f hf hSpec
  have hShort : ∀ i∈T,∀ j,B.parent i=some j →
      i∈forestStepBall (forestTemplateNeighbors t) j L := by
    intro i hi j h
    by_cases hJ : i∈Z
    · simp [B,ForestMarkedChart.cut,hJ] at h
    · have hp : C.parent i=some j := by simpa [B,ForestMarkedChart.cut,hJ] using h
      have hPath := (hTrace.1 i hi).2.2.1
      rw [hp] at hPath
      exact forest_step_ball_mono _ _ _ _ (forest_chart_all_long_off C T w L i hi hJ j hp)
        (forest_actual_trace_in_ball H G t j i _ hPath)
  have hSym : ∀ i j : ForestPosition t,j∈forestTemplateNeighbors t i →
      i∈forestTemplateNeighbors t j := fun i j h=>mem_filter.mpr
        ⟨mem_univ _,(forest_position_adj_symm t i j).mp (mem_filter.mp h).2⟩
  have hRT : 1+2*T.card*L≤R := by
    have h : 2*T.card≤4*N.card := by omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right L h) 1).trans hR
  have hSep : ∀ x∈J,∀ s,∀ y∈J,∀ u,(x,s)≠(y,u) →
      forestChartRoot B (forestPosDepth t) (forestPairSlots i j x s)≠
        forestChartRoot B (forestPosDepth t) (forestPairSlots i j y u) := by
    intro x hx s y hy u hn
    exact forest_contamination_targets_separate B H T (forestPosDepth t) hOp.1
      (forestTemplateNeighbors t) hSym L R hShort hRT M b z hb hz hFar _ _
      (hNsub (hSlots x hx s)) (hNsub (hSlots y hy u))
      (hDistinct x hx s y hy u hn) (hNT (hSlots x hx s)) (hNT (hSlots y hy u))
  obtain ⟨hRoot,hI,hJ',hDis⟩:=forest_pair_roots_pack B T (forestPosDepth t) J i j
    (fun x hx s=>hNT (hSlots x hx s)) hSep
  have hUpper := forest_actual_cut_one_alias_product H G t T Z C w hC hTrace ⟨x₀,hx₀⟩ hAllow
    J hJ tag hTag (fun x=>forestChartRoot B (forestPosDepth t) (i x))
    (fun x=>forestChartRoot B (forestPosDepth t) (j x)) i j p atom hp hRoot hI hJ' hDis hAtom hEdge f hf
  change forestHomTestMass H G t Q≤_
  rw [show forestHomTestMass H G t Q=forestChartIntegrate H T.toList (forestChartWeighted C T none Q) f
    from (hProj Q hSupp f hf).symm]
  let e := 2*(H.card:ℝ)*(4352*ω)^L
  have he : 0≤e := mul_nonneg (mul_nonneg (by norm_num) hH.le) (pow_nonneg (mul_nonneg (by norm_num) hω) L)
  calc
    _ ≤ (1+e)^T.card*forestChartIntegrate H T.toList (forestChartWeighted B T none Q) f := hOp.2.2
    _ ≤ (1+e)^T.card*(atom*p^(J.length-1)) := mul_le_mul_of_nonneg_left hUpper (pow_nonneg (by linarith) _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hCard)
      (mul_nonneg ha (pow_nonneg hp _))
end
end JSP960.CriticalQuery.FixedSample
