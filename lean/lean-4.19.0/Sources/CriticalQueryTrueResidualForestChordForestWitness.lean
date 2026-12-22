module

public import CriticalQueryTrueResidualForestChordMomentRelative
public import CriticalQueryTrueResidualForestChordForestCut
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]
theorem forest_multicomponent_cut_ordered_chords (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (b : ℕ) (hc : t.maxWidth≤b)
    (T J : Finset (ForestPosition t))
    (C : ForestMarkedChart (ForestPosition t) X)
    (w : ForestPosition t→List (ForestPosition t))
    (hC : C.Valid H T (forestPosDepth t))
    (hTrace : (forestPhysicalMarkedChart H G t).Traces C H T w)
    (a : ForestPosition t→Option (ForestPosition t))
    (hSchedule : let U := forestExpandedCutSet C T J w
      let Xp := forestExpandedCutChart (forestPhysicalMarkedChart H G t) C T J
        (fun i=>forestMarkProb H G t none i)
      ∃ L : List (ForestPosition t),L.Nodup ∧ L.toFinset=U ∧
      L.Pairwise (fun i j=>j≠i ∧ Xp.parent j≠some i ∧ a j≠some i))
    (ha : ∀ i∈forestExpandedCutSet C T J w,a i≠some i)
    (B : List (ForestPosition t)) (hB : B.Nodup) (hBset : B.toFinset=T)
    (Q : (ForestPosition t→X)→ℝ)
    (hQ : ∀ f g,(∀ i∈T,f i=g i) → Q f=Q g)
    (hQUpper : ∀ f,(∀ i,f i∈H) → Q f≤1)
    (hClean : ∀ f,(∀ i,f i∈H) → Q f≠0 → ∀ j∈forestExpandedCutSet C T J w,
        ∀ i,a j=some i →
        forestLaterClean G ((forestPosParent t j).map f) (f i) (f j))
    (D d : ℝ) (B₁ B₂ : ℕ) (hD : 0<D) (hd : 0<d) (hN : 0<(H.card:ℝ))
    (hMin : ∀ x∈H,d≤forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H,|forestHostDegree H (forestAdjMatrix G) x/D-1|≤1/32)
    (hBranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (hB₁ : ∀ x∈H,(H.filter (G.Adj x)).card≤B₁)
    (hB₂ : ∀ x∈H,∀ y∈H,x≠y →
      (H.filter (fun z=>G.Adj x z ∧ G.Adj y z)).card≤B₂)
    (f : ForestPosition t→X) (hf : ∀ i,f i∈H) :
  let μ := fun i=>forestMarkProb H G t none i
    let k := ((forestExpandedCutSet C T J w).filter (fun i=>(a i).isSome)).card
    forestChartIntegrate H B
      (fun g=>Q g*(B.map (fun i=>(C.cut J μ).factor none g i)).prod) f ≤
        (max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d))))^k := by
  classical
  let A := forestPhysicalMarkedChart H G t
  let μ := fun i=>forestMarkProb H G t none i
  have hpD : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x :=
    fun x hx=>hd.trans_le (hMin x hx)
  have hne : H.Nonempty := card_pos.mp (by exact_mod_cast hN)
  have hH := forest_allowed_nonempty_from_degree H G hpD
  have hP : (forestAllowed H G none).Nonempty := by exact forest_allowed_root_nonempty _ hne
  have hPos := forest_labelings_pos_of_allowed H G hH t none hP
  have hValid := forest_physical_chart_valid H G t hne hH
  apply forest_cut_completion_ordered_event_bound A C H G univ T J w (forestPosDepth t)
    hC hValid hTrace μ (subset_univ _) _ _ a hSchedule ha B hB hBset Q hQ hQUpper _
    d (2/(H.card:ℝ)) B₁ B₂ hd (by positivity) hMin hB₁ hB₂ _ _ _ f hf
  · intro i _
    exact forest_mark_sum_one H G t none i hPos
  · intro i hi hp
    funext y
    exact forest_actual_traced_root_marginal H G t T C w hTrace i hi hp hne hH y
  · intro g hg hq j hj
    unfold forestChordGuard
    cases h : a j with
    | none => trivial
    | some i =>
      have hL := hClean g hg hq j hj i h
      change forestLaterClean G ((forestExpandedCutChart A C T J μ).parent j |>.map g) (g i) (g j)
      by_cases hs : j∈T ∧ (j∈J ∨ C.parent j=none)
      · simpa [forestExpandedCutChart,hs,forestLaterClean] using hL.1
      · simpa [forestExpandedCutChart,hs,A,forestPhysicalMarkedChart] using hL
  · intro i _ y hy
    have hM := forest_forest_marginal_ratio H G D t b hc hD hN hpD hav hdeg hBranch y hy i
    refine ⟨by unfold μ forestMarkProb; positivity,hM.2.trans ?_⟩
    have he : forestHostStationary H (forestAdjMatrix G) y =
        (forestHostDegree H (forestAdjMatrix G) y / D)/(H.card:ℝ) := by
      rw [forestHostStationary,hav]
      ring
    rw [he,←mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hN).mpr
    linarith [(abs_le.mp (hdeg y hy)).2]
  · intro i _ y hy z hz
    change 0≤forestRawMarkRow H G (forestPosChildShape t i) (some y) z
    unfold forestRawMarkRow
    split
    · apply div_nonneg (Nat.cast_nonneg _)
      exact sum_nonneg (fun _ _=>Nat.cast_nonneg _)
    · exact le_rfl
  · intro i _
    let s := forestPosChildShape t i
    let M := forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
      (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s
    refine ⟨M,?_,?_⟩
    · intro z hz
      have hW : s.maxWidth≤b+1 := (forest_child_shape_width_le t i).trans
        (show t.maxWidth≤b+1 from by
          exact hc.trans (Nat.le_succ _))
      have h := abs_le.mp (hBranch s hW z hz)
      change -(1/32:ℝ)≤M z-1 ∧ M z-1≤1/32 at h
      constructor <;> linarith [h.1,h.2]
    · intro y hy z hz
      exact forest_raw_mark_row_physical H G D s y z hy hz hD hN hpD hav

theorem forest_multicomponent_cut_level_chords (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (b : ℕ) (hc : t.maxWidth≤b)
    (T J : Finset (ForestPosition t))
    (C : ForestMarkedChart (ForestPosition t) X)
    (w : ForestPosition t→List (ForestPosition t))
    (hC : C.Valid H T (forestPosDepth t))
    (hTrace : (forestPhysicalMarkedChart H G t).Traces C H T w)
    (a : ForestPosition t→Option (ForestPosition t))
    (level tie : ForestPosition t→ℕ)
    (hTie : let U := forestExpandedCutSet C T J w
      let Xp := forestExpandedCutChart (forestPhysicalMarkedChart H G t) C T J
        (fun i=>forestMarkProb H G t none i)
      ∀ j∈U,∀ i,Xp.parent j=some i → tie i<tie j)
    (hLevels : let U := forestExpandedCutSet C T J w
      let Xp := forestExpandedCutChart (forestPhysicalMarkedChart H G t) C T J
        (fun i=>forestMarkProb H G t none i)
      ∀ j∈U,∀ i∈U,a j=some i →
      let ci := level (forestChartRoot Xp (forestPosDepth t) i)
      let cj := level (forestChartRoot Xp (forestPosDepth t) j)
      ci<cj ∨ (ci=cj ∧ tie i<tie j))
    (ha : ∀ i∈forestExpandedCutSet C T J w,a i≠some i)
    (B : List (ForestPosition t)) (hB : B.Nodup) (hBset : B.toFinset=T)
    (Q : (ForestPosition t→X)→ℝ)
    (hQ : ∀ f g,(∀ i∈T,f i=g i) → Q f=Q g)
    (hQUpper : ∀ f,(∀ i,f i∈H) → Q f≤1)
    (hClean : ∀ f,(∀ i,f i∈H) → Q f≠0 → ∀ j∈forestExpandedCutSet C T J w,
        ∀ i,a j=some i →
        forestLaterClean G ((forestPosParent t j).map f) (f i) (f j))
    (D d : ℝ) (B₁ B₂ : ℕ) (hD : 0<D) (hd : 0<d) (hN : 0<(H.card:ℝ))
    (hMin : ∀ x∈H,d≤forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H,|forestHostDegree H (forestAdjMatrix G) x/D-1|≤1/32)
    (hBranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (hB₁ : ∀ x∈H,(H.filter (G.Adj x)).card≤B₁)
    (hB₂ : ∀ x∈H,∀ y∈H,x≠y →
      (H.filter (fun z=>G.Adj x z ∧ G.Adj y z)).card≤B₂)
    (f : ForestPosition t→X) (hf : ∀ i,f i∈H) :
  let μ := fun i=>forestMarkProb H G t none i
    let k := ((forestExpandedCutSet C T J w).filter (fun i=>(a i).isSome)).card
    forestChartIntegrate H B
      (fun g=>Q g*(B.map (fun i=>(C.cut J μ).factor none g i)).prod) f ≤
        (max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d))))^k := by
  classical
  let A := forestPhysicalMarkedChart H G t
  let μ := fun i=>forestMarkProb H G t none i
  let Xp := forestExpandedCutChart A C T J μ
  let U := forestExpandedCutSet C T J w
  have hpD : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x :=
    fun x hx=>hd.trans_le (hMin x hx)
  have hne : H.Nonempty := card_pos.mp (by exact_mod_cast hN)
  have hH := forest_allowed_nonempty_from_degree H G hpD
  have hP : (forestAllowed H G none).Nonempty := by exact forest_allowed_root_nonempty _ hne
  have hPos := forest_labelings_pos_of_allowed H G hH t none hP
  have hValid := forest_physical_chart_valid H G t hne hH
  have hXp : Xp.Valid H U (forestPosDepth t) :=
    forest_expanded_cut_valid A C H univ T J w (forestPosDepth t) hC hValid hTrace μ
      (subset_univ _) (fun i _ _=>forest_mark_sum_one H G t none i hPos)
  exact forest_multicomponent_cut_ordered_chords H G t b hc T J C w hC hTrace a
    (forest_chord_order_piece_levels Xp H U (forestPosDepth t) hXp a level tie hTie hLevels)
    ha B hB hBset Q hQ hQUpper hClean D d B₁ B₂ hD hd hN hMin hav hdeg hBranch hB₁ hB₂ f hf

theorem forest_multicomponent_clean_witness_bound (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (b : ℕ) (hc : t.maxWidth≤b)
    (T J : Finset (ForestPosition t))
    (C : ForestMarkedChart (ForestPosition t) X)
    (w : ForestPosition t→List (ForestPosition t))
    (hC : C.Valid H T (forestPosDepth t))
    (hTrace : (forestPhysicalMarkedChart H G t).Traces C H T w)
    (a : ForestPosition t→Option (ForestPosition t))
    (level tie : ForestPosition t→ℕ)
    (hTie : let U := forestExpandedCutSet C T J w
      let Xp := forestExpandedCutChart (forestPhysicalMarkedChart H G t) C T J
        (fun i=>forestMarkProb H G t none i)
      ∀ j∈U,∀ i,Xp.parent j=some i → tie i<tie j)
    (hLevels : let U := forestExpandedCutSet C T J w
      let Xp := forestExpandedCutChart (forestPhysicalMarkedChart H G t) C T J
        (fun i=>forestMarkProb H G t none i)
      ∀ j∈U,∀ i∈U,a j=some i →
      let ci := level (forestChartRoot Xp (forestPosDepth t) i)
      let cj := level (forestChartRoot Xp (forestPosDepth t) j)
      ci<cj ∨ (ci=cj ∧ tie i<tie j))
    (ha : ∀ i∈forestExpandedCutSet C T J w,a i≠some i)
    (F : Finset (ForestPosition t×ForestPosition t))
    (hTagsF : ∀ j∈forestExpandedCutSet C T J w,∀ i,a j=some i →
      (i,j)∈F ∨ (j,i)∈F)
    (L : ℕ)
    (hJ : ∀ i∈J,i∈T ∧ (∃ p,C.parent i=some p) ∧ L≤(w i).length)
    (hMark : forestChordParentSet t F ⊆ T)
    (hOld : ∀ f : ForestPosition t→X,(∀ i,f i∈H) →
      forestCleanJointMass H G t F ≤ forestChartIntegrate H T.toList
        (forestChartWeighted C T none (forestParentCleanJointTest G t F)) f)
    (D d : ℝ) (B₁ B₂ : ℕ) (hD : 0<D) (hd : 0<d) (hN : 0<(H.card:ℝ))
    (hMin : ∀ x∈H,d≤forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H,|forestHostDegree H (forestAdjMatrix G) x/D-1|≤1/32)
    (hBranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (hB₁ : ∀ x∈H,(H.filter (G.Adj x)).card≤B₁)
    (hB₂ : ∀ x∈H,∀ y∈H,x≠y →
      (H.filter (fun z=>G.Adj x z ∧ G.Adj y z)).card≤B₂)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1)
    (hSmall : 2*(H.card:ℝ)*(4352*ω)^L≤1)
    (hSpectral : let A := forestAdjMatrix G
      let π := forestHostStationary H A
      let P := forestHostTransition H A
      ∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g)
    (f : ForestPosition t→X) (hf : ∀ i,f i∈H) :
    let k := ((forestExpandedCutSet C T J w).filter (fun i=>(a i).isSome)).card
    let u := max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d)))
    forestCleanJointMass H G t F≤
      (1+2*(H.card:ℝ)*(4352*ω)^L)^T.card*u^k := by
  classical
    let Q := forestParentCleanJointTest G t F
  let μ := fun i=>forestMarkProb H G t none i
  have hpD : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x :=
    fun x hx=>hd.trans_le (hMin x hx)
  have hRel := (forest_multicomponent_cut_integral_relative H G D t b L hc T J C w hC hTrace hJ
      hD hN hpD hav hdeg hBranch ω hω hω1 hω' hSmall Q T.toList T.nodup_toList
      (fun g _=>(forest_parent_test_upper G t F g).1) f hf hSpectral).2.2
  have hCut := forest_multicomponent_cut_level_chords H G t b hc T J C w hC hTrace a
    level tie hTie hLevels ha T.toList T.nodup_toList (toList_toFinset _) Q
    (fun g g' he=>forest_parent_clean_support G t F g g' (fun i hi=>he i (hMark hi)))
    (fun g _=>(forest_parent_test_upper G t F g).2)
    (fun g _ hq j hj i hij=>forest_parent_test_imp_selected G t F g hq i j (hTagsF j hj i hij))
    D d B₁ B₂ hD hd hN hMin hav hdeg hBranch hB₁ hB₂ f hf
  have he : forestChartIntegrate H T.toList
      (fun g=>Q g*(T.toList.map (fun i=>(C.cut J μ).factor none g i)).prod) f =
       forestChartIntegrate H T.toList (forestChartWeighted (C.cut J μ) T none Q) f := by
    congr 1
    funext g
    unfold forestChartWeighted
    rw [←List.prod_toFinset _ T.nodup_toList,toList_toFinset]
  dsimp only at hCut ⊢
  rw [he] at hCut
  exact ((hOld f hf).trans hRel).trans (mul_le_mul_of_nonneg_left hCut (pow_nonneg
    (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hN.le)
      (pow_nonneg (mul_nonneg (by norm_num) hω) L))) _))


theorem forest_multicomponent_all_witnesses_pattern_upper (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (b L : ℕ) (hc : t.maxWidth≤b)
    (F : Finset (ForestPosition t×ForestPosition t))
    (hF : F⊆forestChordPairs t)
    (D d : ℝ) (B₁ B₂ : ℕ) (hD : 0<D) (hd : 0<d) (hN : 0<(H.card:ℝ))
    (hMin : ∀ x∈H,d≤forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H,|forestHostDegree H (forestAdjMatrix G) x/D-1|≤1/32)
    (hBranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (hB₁ : ∀ x∈H,(H.filter (G.Adj x)).card≤B₁)
    (hB₂ : ∀ x∈H,∀ y∈H,x≠y →
      (H.filter (fun z=>G.Adj x z ∧ G.Adj y z)).card≤B₂)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1)
    (hSmall : 2*(H.card:ℝ)*(4352*ω)^L≤1)
    (hSpec : let A := forestAdjMatrix G
      let π := forestHostStationary H A
      let P := forestHostTransition H A
      ∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g) :
        let μ := fun i=>forestMarkProb H G t none i
    let u := max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d)))
    let ρ := (1+2*(H.card:ℝ)*(4352*ω)^L)^(8*F.card)
    ∃ (C : ForestMarkedChart (ForestPosition t) X) (T : Finset (ForestPosition t))
      (w : ForestPosition t→List (ForestPosition t)),
      let Z := forestChartAllLong C T w L
      let key := forestChartRoot (C.cut Z μ) (forestPosDepth t)
      forestChordParentSet t F⊆T ∧ T.card≤8*F.card ∧ C.Valid H T (forestPosDepth t) ∧
      (forestPhysicalMarkedChart H G t).Traces C H T w ∧
      forestCleanJointMass H G t F ≤ ρ*u^(forestChordPatternTests F key) := by
  classical
  dsimp only
  let V := ForestPosition t
  let A := forestPhysicalMarkedChart H G t
  let μ := fun i=>forestMarkProb H G t none i
  have hpD : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x := fun x hx=>hd.trans_le (hMin x hx)
  have hne : H.Nonempty := card_pos.mp (by exact_mod_cast hN)
  have hH := forest_allowed_nonempty_from_degree H G hpD
  have hP : (forestAllowed H G none).Nonempty := by exact forest_allowed_root_nonempty _ hne
  have hPos := forest_labelings_pos_of_allowed H G hH t none hP
  have hA := forest_physical_chart_valid H G t hne hH
  obtain ⟨C,T,w,hMark,hSize,hC,hTrace,hOld⟩:=forest_clean_joint_mass_le_projected H G t F hne hH
  let Z := forestChartAllLong C T w L
  let key := forestChartRoot (C.cut Z μ) (forestPosDepth t)
  let Xp := forestExpandedCutChart A C T Z μ
  let U := forestExpandedCutSet C T Z w
  let u := max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d)))
  have hu : 0≤u := (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) hN.le)).trans (le_max_left _ _)
  have hRoot (i : V) (hi : i∈T) : forestChartRoot Xp (forestPosDepth t) i=key i :=
    forest_cut_expanded_same_mark_root A C H univ T Z w (forestPosDepth t) hC hA hTrace μ
      (subset_univ _) (fun i _ _=>forest_mark_sum_one H G t none i hPos) i hi
  have hF_T : ∀ e∈F,e.1∈T ∧ e.2∈T := by
    intro e he
    exact ⟨hMark (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ he))),
      hMark (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ he)))⟩
  obtain ⟨hDiff,hSwap⟩:=forest_chord_canonical_endpoints t F hF
  have hF_U : ∀ e∈F,e.1∈U ∧ e.2∈U ∧ e.1≠e.2 := fun e he=>
    ⟨mem_union_left _ (hF_T e he).1,mem_union_left _ (hF_T e he).2,hDiff e he⟩
  obtain ⟨a,lev,tie,hCount,hOrd,hRank⟩ := forest_chord_select_all_components U F key
    (forestPosDepth t) hF_U hSwap
  have hTie : ∀ j∈U,∀ i,Xp.parent j=some i → tie i<tie j := by
    have hV := forest_expanded_cut_valid A C H univ T Z w (forestPosDepth t) hC hA hTrace μ
      (subset_univ _) (fun i _ _=>forest_mark_sum_one H G t none i hPos)
    intro j hj i hp
    exact hRank i j (hV.1 j hj i hp).2
  have hLevel : ∀ j∈U,∀ i∈U,a j=some i →
      let ci := lev (forestChartRoot Xp (forestPosDepth t) i)
      let cj := lev (forestChartRoot Xp (forestPosDepth t) j)
      ci<cj ∨ (ci=cj ∧ tie i<tie j) := by
    intro j hj i hi h
    have hTag := hOrd j i h
    have hNodes : i∈T ∧ j∈T := hTag.2.2.1.elim
      (fun he=>hF_T (i,j) he) (fun he=>And.symm (hF_T (j,i) he))
    dsimp only
    rw [hRoot i hNodes.1,hRoot j hNodes.2]
    exact hTag.2.2.2
  have ha : ∀ i∈U,a i≠some i := by
    intro i hi he
    rcases (hOrd i i he).2.2.2 with h|⟨_,h⟩ <;> exact Nat.lt_irrefl _ h
  obtain ⟨x,hx⟩:=hne
  let f : V→X := fun _=>x
  have hTrue := forest_multicomponent_clean_witness_bound H G t b hc T Z C w hC hTrace a lev tie hTie hLevel ha F
    (fun j _ i h=>(hOrd j i h).2.2.1) L (forest_chart_all_long_on C T w L) hMark hOld
    D d B₁ B₂ hD hd hN hMin hav hdeg hBranch hB₁ hB₂ ω hω hω1 hω' hSmall hSpec f (fun _=>hx)
  change (U.filter (fun j=>(a j).isSome)).card=forestChordPatternTests F key at hCount
  dsimp only at hTrue
  change forestCleanJointMass H G t F≤
    (1+2*(H.card:ℝ)*(4352*ω)^L)^T.card*u^((U.filter (fun j=>(a j).isSome)).card) at hTrue
  rw [hCount] at hTrue
  refine ⟨C,T,w,hMark,hSize,hC,hTrace,hTrue.trans ?_⟩
  have hOne : 1≤1+2*(H.card:ℝ)*(4352*ω)^L := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) hN.le) (pow_nonneg (mul_nonneg (by norm_num) hω) L))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOne hSize) (pow_nonneg hu _)
end
end JSP960.CriticalQuery.FixedSample

