module

public import CriticalQueryTrueResidualForestChordActualCutIntegral
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*}

theorem forest_parent_test_upper (G : SimpleGraph X) (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) (g : ForestPosition t→X) :
    0≤forestParentCleanJointTest G t F g ∧ forestParentCleanJointTest G t F g≤1 := by
  unfold forestParentCleanJointTest
  split <;> norm_num

theorem forest_parent_test_imp_selected (G : SimpleGraph X) (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) (g : ForestPosition t→X)
    (hg : forestParentCleanJointTest G t F g≠0) (i j : ForestPosition t)
    (hij : (i,j)∈F ∨ (j,i)∈F) :
    forestLaterClean G ((forestPosParent t j).map g) (g i) (g j) := by
  have h : ∀ ij∈F,forestPhysicalParentClean G t g ij.1 ij.2 := by
    by_contra hn
    exact hg (ite_eq_right hn)
  rcases hij with hij|hji
  · exact (h (i,j) hij).1
  · exact (h (j,i) hji).2
variable [Fintype X] [DecidableEq X]

/-- Direct probability bound for a real clean witness under the original
hom law. Long-link replacement is multiplicative relative to the full
test; the selected physical later reads supply the exponent. -/
theorem forest_actual_clean_witness_bound (H : Finset X) (G : SimpleGraph X)
    (c : ForestShape) (b : ℕ) (hc : c.maxWidth≤b)
    (T J : Finset (ForestPosition (ForestTop c)))
    (C : ForestMarkedChart (ForestPosition (ForestTop c)) X)
    (w : ForestPosition (ForestTop c)→List (ForestPosition (ForestTop c)))
    (hC : C.Valid H T (forestPosDepth (ForestTop c)))
    (hTrace : (forestPhysicalMarkedChart H G (ForestTop c)).Traces C H T w)
    (a : ForestPosition (ForestTop c)→Option (ForestPosition (ForestTop c)))
    (level tie : ForestPosition (ForestTop c)→ℕ)
    (hTie : let t := ForestTop c
      let U := forestExpandedCutSet C T J w
      let Xp := forestExpandedCutChart (forestPhysicalMarkedChart H G t) C T J
        (fun i=>forestMarkProb H G t none i)
      ∀ j∈U,∀ i,Xp.parent j=some i → tie i<tie j)
    (hLevels : let t := ForestTop c
      let U := forestExpandedCutSet C T J w
      let Xp := forestExpandedCutChart (forestPhysicalMarkedChart H G t) C T J
        (fun i=>forestMarkProb H G t none i)
      ∀ j∈U,∀ i∈U,a j=some i →
      let ci := level (forestChartRoot Xp (forestPosDepth t) i)
      let cj := level (forestChartRoot Xp (forestPosDepth t) j)
      ci<cj ∨ (ci=cj ∧ tie i<tie j))
    (ha : ∀ i∈forestExpandedCutSet C T J w,a i≠some i)
    (F : Finset (ForestPosition (ForestTop c)×ForestPosition (ForestTop c)))
    (hTagsF : ∀ j∈forestExpandedCutSet C T J w,∀ i,a j=some i →
      (i,j)∈F ∨ (j,i)∈F)
    (L : ℕ)
    (hJ : ∀ i∈J,i∈T ∧ (∃ p,C.parent i=some p) ∧ L≤(w i).length)
    (hMark : forestChordParentSet (ForestTop c) F ⊆ T)
    (hOld : ∀ f : ForestPosition (ForestTop c)→X,(∀ i,f i∈H) →
      forestCleanJointMass H G (ForestTop c) F ≤ forestChartIntegrate H T.toList
        (forestChartWeighted C T none (forestParentCleanJointTest G (ForestTop c) F)) f)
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
    (f : ForestPosition (ForestTop c)→X) (hf : ∀ i,f i∈H) :
    let k := ((forestExpandedCutSet C T J w).filter (fun i=>(a i).isSome)).card
    let u := max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d)))
    forestCleanJointMass H G (ForestTop c) F≤
      (1+2*(H.card:ℝ)*(4352*ω)^L)^T.card*u^k := by
  classical
  let t := ForestTop c
  let Q := forestParentCleanJointTest G t F
  let μ := fun i=>forestMarkProb H G t none i
  have hpD : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x :=
    fun x hx=>hd.trans_le (hMin x hx)
  have hRel := (forest_actual_cut_integral_relative H G D c b L hc T J C w hC hTrace hJ
      hD hN hpD hav hdeg hBranch ω hω hω1 hω' hSmall Q T.toList T.nodup_toList
      (fun g _=>(forest_parent_test_upper G t F g).1) f hf hSpectral).2.2
  have hCut := forest_actual_cut_level_chords H G c b hc T J C w hC hTrace a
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

end
end JSP960.CriticalQuery.FixedSample
