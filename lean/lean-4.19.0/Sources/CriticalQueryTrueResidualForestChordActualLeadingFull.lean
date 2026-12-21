module

public import CriticalQueryTrueResidualForestChordLeadingCompose
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem forest_actual_hom_leading_edges (H : Finset X) (G : SimpleGraph X)
    (c : ForestShape) (bnd L R : ℕ) (hc : c.maxWidth≤bnd)
    (F : Finset (ForestPosition (ForestTop c)×ForestPosition (ForestTop c)))
    (hFar : let M := forestChordEndpointSet (ForestTop c) F
      ∀ i∈M,∀ j∈M,i≠j → j∉forestStepBall (forestTemplateNeighbors (ForestTop c)) i R)
    (hR : 1+8*F.card*L≤R)
    (hDistinct : ∀ x∈F,∀ s,∀ y∈F,∀ t,(x,s)≠(y,t) →
      forestPairSlots Prod.fst Prod.snd x s≠forestPairSlots Prod.fst Prod.snd y t)
    (p δ D : ℝ) (hp : 0<p) (hD : 0<D) (hH : 0<(H.card:ℝ))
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
    (hEdge : let μ := fun k=>forestMarkProb H G (ForestTop c) none k
      ∀ x∈F, |((∑ y∈H,∑ z∈H,μ x.1 y*μ x.2 z*forestAdjMatrix G y z)/p)-1|≤δ) :
    let E := (F.card:ℝ)*δ
    |forestHomTestMass H G (ForestTop c) (forestChordEdgesTest G (ForestTop c) F)-p^F.card| ≤
      p^F.card*((1+2*(H.card:ℝ)*(4352*ω)^L)^(4*F.card)*(1+E+Real.exp E*E^2)-1) := by
  classical
  dsimp only
  let t := ForestTop c
  let V := ForestPosition t
  let M := forestChordEndpointSet t F
  let J := F.toList
  let Q := forestChordEdgesTest G t F
  let μ := fun k=>forestMarkProb H G t none k
  have hne : H.Nonempty := card_pos.mp (by exact_mod_cast hH)
  have hAllow := forest_allowed_nonempty_from_degree H G hPos
  obtain ⟨C,T,w,hMT,hCard,hC,hTrace,hProj⟩:=forest_hom_test_projection H G t M hne hAllow
  let Z := forestChartAllLong C T w L
  let B := C.cut Z μ
  obtain ⟨x₀,hx₀⟩ := hne
  let f : V→X := fun _=>x₀
  have hf : ∀ i,f i∈H := fun _=>hx₀
  have hMC : M.card≤2*F.card := by
    unfold M forestChordEndpointSet
    exact (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add card_image_le card_image_le)
  have hNum : T.card≤4*F.card := by omega
  have hRT : 2*T.card*L≤R := by
    have hh : 2*T.card≤8*F.card := by omega
    exact (Nat.mul_le_mul_right L hh).trans (by omega)
  have hM (x : V×V) (hx : x∈J) (s : Bool) : forestPairSlots Prod.fst Prod.snd x s∈M := by
    have hx' : x∈F := mem_toList.mp hx
    cases s
    · exact mem_union_left _ (mem_image_of_mem _ hx')
    · exact mem_union_right _ (mem_image_of_mem _ hx')
  have hSupp : ∀ g g' : V→X,(∀ v∈M,g v=g' v) → Q g=Q g' := by
    intro g g' he
    apply prod_congr rfl
    intro x hx
    have hx' : x∈J := mem_toList.mpr hx
    have hI : g x.1=g' x.1 := he _ (hM x hx' false)
    have hJ : g x.2=g' x.2 := he _ (hM x hx' true)
    rw [hI,hJ]
  have hNN : ∀ g : V→X,0≤Q g := forest_chord_edge_test_nonneg G t F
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
  have hSym : ∀ i j : V,j∈forestTemplateNeighbors t i →
      i∈forestTemplateNeighbors t j := fun i j h=>mem_filter.mpr
        ⟨mem_univ _,(forest_position_adj_symm t i j).mp (mem_filter.mp h).2⟩
  have hSep : ∀ x∈J,∀ s,∀ y∈J,∀ u,(x,s)≠(y,u) →
      forestChartRoot B (forestPosDepth t) (forestPairSlots Prod.fst Prod.snd x s)≠
        forestChartRoot B (forestPosDepth t) (forestPairSlots Prod.fst Prod.snd y u) := by
    intro x hx s y hy u hn he
    have hX := hM x hx s
    have hY := hM y hy u
    have hNe := hDistinct x (mem_toList.mp hx) s y (mem_toList.mp hy) u hn
    have h1 : forestPairSlots Prod.fst Prod.snd x s∈forestChartPiece B T (forestPosDepth t)
        (forestChartRoot B (forestPosDepth t) (forestPairSlots Prod.fst Prod.snd x s)) :=
      mem_filter.mpr ⟨hMT hX,rfl⟩
    have h2 : forestPairSlots Prod.fst Prod.snd y u∈forestChartPiece B T (forestPosDepth t)
        (forestChartRoot B (forestPosDepth t) (forestPairSlots Prod.fst Prod.snd x s)) :=
      mem_filter.mpr ⟨hMT hY,he.symm⟩
    exact hFar _ hX _ hY hNe (forest_step_ball_mono _ _ _ _ hRT
      (forest_chart_piece_diameter_ball B H T (forestPosDepth t) hOp.1 _ hSym L hShort _ _ _ h1 h2))
  obtain ⟨hRoot,hI,hJ',hDis⟩:=forest_pair_roots_pack B T (forestPosDepth t)
    J Prod.fst Prod.snd (fun x hx s=>hMT (hM x hx s)) hSep
  have hCut := forest_actual_cut_pair_product_relative H G t T Z C w hC hTrace ⟨x₀,hx₀⟩ hAllow
    J F.nodup_toList (fun x=>forestChartRoot B (forestPosDepth t) x.1)
    (fun x=>forestChartRoot B (forestPosDepth t) x.2) Prod.fst Prod.snd p δ hp hRoot hI hJ' hDis
    (fun x hx=>hEdge x (mem_toList.mp hx)) f hf
  dsimp only at hCut
  have hQ : (fun g : V→X=>(J.map (fun x=>forestAdjMatrix G (g x.1) (g x.2))).prod)=Q := by
    funext g
    rw [←List.prod_toFinset _ F.nodup_toList,show J.toFinset=F from toList_toFinset F]
    rfl
  rw [hQ,show J.length=F.card from length_toList F] at hCut
  change |forestHomTestMass H G t Q-p^F.card|≤_
  rw [show forestHomTestMass H G t Q=forestChartIntegrate H T.toList (forestChartWeighted C T none Q) f
    from (hProj Q hSupp f hf).symm]
  let e := 2*(H.card:ℝ)*(4352*ω)^L
  have he : 0≤e := mul_nonneg (mul_nonneg (by norm_num) hH.le) (pow_nonneg (mul_nonneg (by norm_num) hω) L)
  have hOldNN : 0≤forestChartIntegrate H T.toList (forestChartWeighted C T none Q) f := by
    rw [hProj Q hSupp f hf]
    exact sum_nonneg (fun a _=>div_nonneg (hNN _) (Nat.cast_nonneg _))
  have hePos : 0<1+e := by linarith only [he]
  have hCutNN : 0≤forestChartIntegrate H T.toList (forestChartWeighted B T none Q) f :=
    nonneg_of_mul_nonneg_right (hOldNN.trans hOp.2.2) (pow_pos hePos T.card)
  have hError := forest_leading_error_compose _ _ p e _ _ _ _ he hSmall hCutNN hNum hOp.2 hCut
  exact hError.trans_eq (by unfold e; ring)
end
end JSP960.CriticalQuery.FixedSample
