module

public import CriticalQueryTrueResidualForestChordNoDefCount
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem forest_chord_canonical_endpoints (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) (hF : F⊆forestChordPairs t) :
    (∀ e∈F,e.1≠e.2) ∧ (∀ e∈F,e.swap∉F) := by
  classical
  constructor
  · intro e he hn
    have h := (mem_filter.mp (hF he)).2.1
    rw [hn] at h
    exact (lt_irrefl _) h
  · intro e he hs
    have h := (mem_filter.mp (hF he)).2.1
    have h' := (mem_filter.mp (hF hs)).2.1
    exact (lt_asymm h h')

/-- Every original clean witness, with no supplied schedule, has its
finite cut chart chosen by the verified projection. Its actual
probability is at most the spectral inflation times the exact
nonleading pattern exponent of the component scheduler. -/
theorem forest_actual_all_witnesses_pattern_upper (H : Finset X) (G : SimpleGraph X)
    (c : ForestShape) (b L : ℕ) (hc : c.maxWidth≤b)
    (F : Finset (ForestPosition (ForestTop c)×ForestPosition (ForestTop c)))
    (hF : F⊆forestChordPairs (ForestTop c))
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
    let t := ForestTop c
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
  let t := ForestTop c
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
  have hTrue := forest_actual_clean_witness_bound H G c b hc T Z C w hC hTrace a lev tie hTie hLevel ha F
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
