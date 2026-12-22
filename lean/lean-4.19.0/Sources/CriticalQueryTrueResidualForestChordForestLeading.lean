module

public import CriticalQueryTrueResidualForestChordMomentRelative
public import CriticalQueryTrueResidualForestChordForestCut
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]
theorem forest_multicomponent_hom_leading_edges (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (bnd L R : ℕ) (hc : t.maxWidth≤bnd)
    (F : Finset (ForestPosition t×ForestPosition t))
    (hFar : let M := forestChordEndpointSet t F
      ∀ i∈M,∀ j∈M,i≠j → j∉forestStepBall (forestTemplateNeighbors t) i R)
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
    (hEdge : let μ := fun k=>forestMarkProb H G t none k
      ∀ x∈F, |((∑ y∈H,∑ z∈H,μ x.1 y*μ x.2 z*forestAdjMatrix G y z)/p)-1|≤δ) :
    let E := (F.card:ℝ)*δ
    |forestHomTestMass H G t (forestChordEdgesTest G t F)-p^F.card| ≤
      p^F.card*((1+2*(H.card:ℝ)*(4352*ω)^L)^(4*F.card)*(1+E+Real.exp E*E^2)-1) := by
  classical
  dsimp only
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
  have hOp := forest_multicomponent_cut_integral_relative H G D t bnd L hc T Z C w hC hTrace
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

theorem forest_multicomponent_hom_alias_bound (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (bnd L R : ℕ) (hc : t.maxWidth≤bnd)
    (M N : Finset (ForestPosition t)) (b z : ForestPosition t)
    (hb : b∈M) (hz : z∈forestTemplateNeighbors t b)
    (hFar : ∀ i∈M,∀ j∈M,i≠j →
      j∉forestStepBall (forestTemplateNeighbors t) i R)
    (hR : 1+4*N.card*L≤R) (hNsub : N⊆insert z (M.erase b))
    (J : List I) (hJ : J.Nodup) (tag : I) (hTag : tag∈J)
    (i j : I→ForestPosition t)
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
    (hAtom : ∀ y∈H,forestMarkProb H G t none (j tag) y≤atom)
    (hEdge : let μ := fun k=>forestMarkProb H G t none k
      ∀ x∈J,x≠tag → (∑ y∈H,∑ z∈H,μ (i x) y*μ (j x) z*forestAdjMatrix G y z)≤p) :
    let K := fun x y z=>if x=tag then (if y=z then (1:ℝ) else 0) else forestAdjMatrix G y z
    forestHomTestMass H G t (fun g=>(J.map (fun x=>K x (g (i x)) (g (j x)))).prod) ≤
      (1+2*(H.card:ℝ)*(4352*ω)^L)^(2*N.card)*(atom*p^(J.length-1)) := by
  classical
  dsimp only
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
  have hOp := forest_multicomponent_cut_integral_relative H G D t bnd L hc T Z C w hC hTrace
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

theorem forest_multicomponent_hom_cleaning_alias_upper (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (bnd L R : ℕ) (hc : t.maxWidth≤bnd)
    (F : Finset (ForestPosition t×ForestPosition t))
    (tag : ForestPosition t×ForestPosition t) (hTag : tag∈F)
    (rev : Bool) (z : ForestPosition t)
    (hz : z∈forestTemplateNeighbors t (if rev then tag.1 else tag.2))
    (hFar : let M := forestChordEndpointSet t F
      ∀ i∈M,∀ j∈M,i≠j → j∉forestStepBall (forestTemplateNeighbors t) i R)
    (hR : 1+8*F.card*L≤R)
    (hDistinct : ∀ x∈F,∀ s,∀ y∈F,∀ t,(x,s)≠(y,t) →
      forestPairSlots Prod.fst Prod.snd x s≠forestPairSlots Prod.fst Prod.snd y t)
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
    (hAtom : ∀ y∈H,forestMarkProb H G t none z y≤atom)
    (hEdge : let μ := fun k=>forestMarkProb H G t none k
      ∀ x∈F,x≠tag → (∑ y∈H,∑ z∈H,μ x.1 y*μ x.2 z*forestAdjMatrix G y z)≤p) :
    forestHomTestMass H G t (fun g=>forestChordContamination G t F g tag z rev) ≤
      (1+2*(H.card:ℝ)*(4352*ω)^L)^(4*F.card)*(atom*p^(F.card-1)) := by
  classical
  let V := ForestPosition t
  let M := forestChordEndpointSet t F
  let J := F.toList
  let i := fun (e : V×V)=>if e=tag ∧ rev=true then e.2 else e.1
  let j := fun (e : V×V)=>if e=tag ∧ rev=true then e.1 else e.2
  let b := j tag
  let N := insert z (M.erase b)
  let j' := Function.update j tag z
  have hz' : z∈forestTemplateNeighbors t b := by
    cases rev <;> simpa [b,j] using hz
  have hTag' : tag∈J := mem_toList.mpr hTag
  have hSlot (e : V×V) (s : Bool) :
      forestPairSlots i j e s=forestPairSlots Prod.fst Prod.snd e (if e=tag ∧ rev=true then !s else s) := by
    cases s <;> by_cases hh : e=tag ∧ rev=true <;> simp [forestPairSlots,i,j,hh]
  have hM : ∀ e∈J,∀ s,forestPairSlots i j e s∈M := by
    intro e he s
    have he' : e∈F := mem_toList.mp he
    rw [hSlot]
    have hBase (r : Bool) : forestPairSlots Prod.fst Prod.snd e r∈M := by
      cases r
      · exact mem_union_left _ (mem_image_of_mem _ he')
      · exact mem_union_right _ (mem_image_of_mem _ he')
    exact hBase _
  have hInj : ∀ x∈J,∀ s,∀ y∈J,∀ t,(x,s)≠(y,t) →
      forestPairSlots i j x s≠forestPairSlots i j y t := by
    intro x hx s y hy r hn
    rw [hSlot,hSlot]
    apply hDistinct x (mem_toList.mp hx) _ y (mem_toList.mp hy) _
    intro he
    have hxy : x=y := congrArg Prod.fst he
    subst y
    have hh := congrArg Prod.snd he
    have hsr : s=r := by
      by_cases hcond : x=tag ∧ rev=true
      · simp only [hcond] at hh
        cases s <;> cases r <;> simp_all
      · simpa [hcond] using hh
    exact hn (congrArg (fun q : Bool=>(x,q)) hsr)
  have hb : b∈M := hM tag hTag' true
  have hBZ : b≠z := by
    intro h
    subst z
    have hAdj := (mem_filter.mp hz').2
    have he := (forest_pos_adj_iff_parent t b b).mp hAdj
    rcases he with he|he <;> have hh := (forest_pos_parent_is_edge t b b he).2 <;> omega
  have hzM : z∉M := by
    intro hzM
    have hNear : z∈forestStepBall (forestTemplateNeighbors t) b 1 := mem_biUnion.mpr
      ⟨b,mem_singleton_self _,mem_insert_of_mem hz'⟩
    exact hFar b hb z hzM hBZ (forest_step_ball_mono _ _ _ _ (by omega) hNear)
  obtain ⟨hCard,hSlots,hDistinct'⟩:=forest_pair_replace_one_slot J tag hTag' i j M z hM hzM hInj
  have hMC : M.card≤2*F.card := by
    unfold M forestChordEndpointSet
    exact (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add card_image_le card_image_le)
  have hNC : N.card≤2*F.card := hCard.trans hMC
  have hRN : 1+4*N.card*L≤R := by
    have he : 4*N.card≤8*F.card := by omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right L he) 1).trans hR
  have hEdge' : ∀ x∈J,x≠tag → (∑ y∈H,∑ z∈H,
      forestMarkProb H G t none (i x) y*forestMarkProb H G t none (j' x) z*forestAdjMatrix G y z)≤p := by
    intro x hx h
    simpa [i,j,j',h,Function.update_of_ne] using hEdge x (mem_toList.mp hx) h
  have hAlias := forest_multicomponent_hom_alias_bound H G t bnd L R hc M N b z hb hz'
    hFar hRN (Subset.rfl) J F.nodup_toList tag hTag' i j' hSlots hDistinct' p atom D hp ha hD hH hPos hav hdeg
      hBranch ω hω hω1 hω' hSmall hSpec
      (fun y hy=>by simpa [j'] using hAtom y hy) hEdge'
  dsimp only at hAlias
  let K := fun e y z=>if e=tag then (if y=z then (1:ℝ) else 0) else forestAdjMatrix G y z
  have he : (fun g=>forestChordContamination G t F g tag z rev) =
      (fun g=>(J.map (fun e=>K e (g (i e)) (g (j' e)))).prod) := by
    funext g
    rw [←List.prod_toFinset _ F.nodup_toList,show J.toFinset=F from toList_toFinset F,
      ←prod_erase_mul _ _ hTag]
    have hProd : (∏ e∈F.erase tag,K e (g (i e)) (g (j' e)))=
        forestChordEdgesTest G t (F.erase tag) g := by
      apply prod_congr rfl
      intro e he
      have h := (mem_erase.mp he).1
      simp [K,i,j,j',h,Function.update_of_ne]
    rw [hProd]
    unfold forestChordContamination
    rw [mul_comm]
    cases rev <;> simp [K,i,j']
  rw [he]
  have hAliasK : forestHomTestMass H G t
      (fun g=>(J.map (fun e=>K e (g (i e)) (g (j' e)))).prod) ≤
      (1+2*(H.card:ℝ)*(4352*ω)^L)^(2*N.card)*(atom*p^(J.length-1)) := by
    convert hAlias using 1
    unfold K
    congr 8
    funext g
    congr 1
    apply List.map_congr_left
    intro e _
    by_cases h : e=tag <;> by_cases hz : g (i e)=g (j' e) <;> simp [h,hz]
  refine hAliasK.trans ?_
  have he' : 0≤2*(H.card:ℝ)*(4352*ω)^L :=
    mul_nonneg (mul_nonneg (by norm_num) hH.le) (pow_nonneg (mul_nonneg (by norm_num) hω) L)
  rw [show J.length=F.card from length_toList F]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega))
    (mul_nonneg ha (pow_nonneg hp _))

theorem forest_multicomponent_hom_leading_clean (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (bnd L R : ℕ) (hc : t.maxWidth≤bnd)
    (F : Finset (ForestPosition t×ForestPosition t))
    (hFar : let M := forestChordEndpointSet t F
      ∀ i∈M,∀ j∈M,i≠j → j∉forestStepBall (forestTemplateNeighbors t) i R)
    (hR : 1+8*F.card*L≤R)
    (hDistinct : ∀ x∈F,∀ s,∀ y∈F,∀ t,(x,s)≠(y,t) →
      forestPairSlots Prod.fst Prod.snd x s≠forestPairSlots Prod.fst Prod.snd y t)
    (p δ D : ℝ) (hp : 0<p) (hδ : 0≤δ) (hD : 0<D) (hH : 0<(H.card:ℝ))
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
    (hEdge : let μ := fun k=>forestMarkProb H G t none k
      ∀ x∈F, |((∑ y∈H,∑ z∈H,μ x.1 y*μ x.2 z*forestAdjMatrix G y z)/p)-1|≤δ) :
    let E := (F.card:ℝ)*δ
    let ρ := (1+2*(H.card:ℝ)*(4352*ω)^L)^(4*F.card)
    |forestCleanJointMass H G t F-p^F.card| ≤
      p^F.card*(ρ*(1+E+Real.exp E*E^2)-1) +
        (2*F.card*(bnd+2:ℕ):ℝ)*(ρ*((2/(H.card:ℝ))*(p*(1+δ))^(F.card-1))) := by
  classical
  dsimp only
  let ρ := (1+2*(H.card:ℝ)*(4352*ω)^L)^(4*F.card)
  let p' := p*(1+δ)
  have hp' : 0≤p' := mul_nonneg hp.le (by linarith)
  have hρ : 0≤ρ := pow_nonneg (by positivity) _
  have hBase := forest_multicomponent_hom_leading_edges H G t bnd L R hc F hFar hR hDistinct p δ D hp hD hH
    hPos hav hdeg hBranch ω hω hω1 hω' hSmall hSpec hEdge
  have hne : H.Nonempty := card_pos.mp (by exact_mod_cast hH)
  have hAllow := forest_allowed_nonempty_from_degree H G hPos
  have hAllow₀ : (forestAllowed H G none).Nonempty := by exact forest_allowed_root_nonempty _ hne
  have hHpos := forest_labelings_pos_of_allowed H G hAllow t none hAllow₀
  have hAtom (z : ForestPosition t) (y : X) (hy : y∈H) :
      forestMarkProb H G t none z y≤2/(H.card:ℝ) := by
    have hM := (forest_forest_marginal_ratio H G D t bnd hc hD hH hPos hav hdeg hBranch y hy z).2
    refine hM.trans ?_
    have he : forestHostStationary H (forestAdjMatrix G) y=
        (forestHostDegree H (forestAdjMatrix G) y / D)/(H.card:ℝ) := by
      rw [forestHostStationary,hav]; ring
    rw [he,←mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hH).mpr
    linarith [(abs_le.mp (hdeg y hy)).2]
  have hWidth : t.maxWidth≤bnd+1 := by
    exact hc.trans (Nat.le_succ _)
  have hNb (v : ForestPosition t) : (forestTemplateNeighbors t v).card≤bnd+2 := by
    rw [forest_template_neighbors_card]
    have hv := (forest_max_width_iff_child_width t (bnd+1)).mp hWidth |>.2 v
    split <;> omega
  let E := ρ*((2/(H.card:ℝ))*p'^(F.card-1))
  have hE : 0≤E := mul_nonneg hρ (mul_nonneg (div_nonneg (by norm_num) hH.le) (pow_nonneg hp' _))
  have hEdge' : let μ := fun k=>forestMarkProb H G t none k
      ∀ x∈F, (∑ y∈H,∑ z∈H,μ x.1 y*μ x.2 z*forestAdjMatrix G y z)≤p' := by
    dsimp only
    intro x hx
    have hh := (abs_le.mp (hEdge x hx)).2
    let q := ∑ y∈H,∑ z∈H,forestMarkProb H G t none x.1 y*forestMarkProb H G t none x.2 z*forestAdjMatrix G y z
    change q/p-1≤δ at hh
    have hq : q/p≤1+δ := by linarith only [hh]
    change q≤p*(1+δ)
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp hq
  have hClean := forest_hom_cleaning_bill H G t F (bnd+2) hNb E hE
    (fun tag ht rev z hz=>forest_multicomponent_hom_cleaning_alias_upper H G t bnd L R hc F tag ht rev z hz
      hFar hR hDistinct p' (2/(H.card:ℝ)) D hp' (div_nonneg (by norm_num) hH.le)
      hD hH hPos hav hdeg hBranch ω hω hω1 hω' hSmall hSpec (hAtom z)
      (fun x hx _=>hEdge' x hx))
  have hOrd : forestCleanJointMass H G t F≤forestHomTestMass H G t (forestChordEdgesTest G t F) := by
    rw [←forest_hom_mass_clean]
    exact forest_hom_mass_mono H G t _ _ (forest_clean_below_edge_test G t F)
  calc
    _ = |(forestCleanJointMass H G t F-forestHomTestMass H G t (forestChordEdgesTest G t F))+
        (forestHomTestMass H G t (forestChordEdgesTest G t F)-p^F.card)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by
      rw [abs_of_nonpos (sub_nonpos.mpr hOrd),neg_sub,add_comm]
      exact add_le_add hBase hClean)
end
end JSP960.CriticalQuery.FixedSample

