module

public import CriticalQueryTrueResidualForestChordLeadingPhysical
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I X : Type*} [DecidableEq I] [DecidableEq X]

/-- One replaced chord can instead test an alias with an extra physical
neighbor. Only that pair pays an atom-scale probability. The remaining
disjoint pairs each pay their normal edge-scale probability. -/
theorem forest_actual_cut_one_alias_product (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (T Z : Finset (ForestPosition t))
    (C : ForestMarkedChart (ForestPosition t) X) (w : ForestPosition t→List (ForestPosition t))
    (hC : C.Valid H T (forestPosDepth t))
    (hTrace : (forestPhysicalMarkedChart H G t).Traces C H T w)
    (hne : H.Nonempty) (hH : ∀ x∈H,(forestAllowed H G (some x)).Nonempty)
    (J : List I) (hJ : J.Nodup) (tag : I) (hTag : tag∈J) (a b i j : I→ForestPosition t)
    (p atom : ℝ) (hp : 0≤p)
    (hRoots : ∀ x∈J,a x≠b x)
    (hi : ∀ x∈J,i x∈forestChartPiece (C.cut Z (fun k=>forestMarkProb H G t none k)) T (forestPosDepth t) (a x))
    (hj : ∀ x∈J,j x∈forestChartPiece (C.cut Z (fun k=>forestMarkProb H G t none k)) T (forestPosDepth t) (b x))
    (hDis : let D := C.cut Z (fun k=>forestMarkProb H G t none k)
      let P := forestChartPiece D T (forestPosDepth t)
      ∀ x∈J,∀ y∈J,x≠y → Disjoint (P (a x)∪P (b x)) (P (a y)∪P (b y)))
    (hAtom : ∀ z∈H,forestMarkProb H G t none (j tag) z≤atom)
    (hEdge : let μ := fun k=>forestMarkProb H G t none k
      ∀ x∈J,x≠tag → (∑ y∈H,∑ z∈H,μ (i x) y*μ (j x) z*forestAdjMatrix G y z)≤p)
    (f : ForestPosition t→X) (hf : ∀ k,f k∈H) :
    let μ := fun k=>forestMarkProb H G t none k
    let B := C.cut Z μ
    let K := fun x y z=>if x=tag then (if y=z then (1:ℝ) else 0) else forestAdjMatrix G y z
    forestChartIntegrate H T.toList (forestChartWeighted B T none
      (fun g=>(J.map (fun x=>K x (g (i x)) (g (j x)))).prod)) f ≤ atom*p^(J.length-1) := by
  classical
  dsimp only
  let μ := fun k=>forestMarkProb H G t none k
  let K := fun x y z=>if x=tag then (if y=z then (1:ℝ) else 0) else forestAdjMatrix G y z
  let q := fun x=>∑ y∈H,∑ z∈H,K x y z*μ (i x) y*μ (j x) z
  change forestChartIntegrate H T.toList (forestChartWeighted (C.cut Z μ) T none
    (fun g=>(J.map (fun x=>K x (g (i x)) (g (j x)))).prod)) f ≤ _
  rw [forest_actual_cut_full_disjoint_pairs H G t T Z C w hC hTrace hne hH J hJ a b i j
      K hRoots hi hj hDis f hf]
  change (J.map q).prod≤_
  rw [←List.prod_toFinset _ hJ]
  have hmem : tag∈J.toFinset := List.mem_toFinset.mpr hTag
  rw [←prod_erase_mul _ _ hmem]
  have hP : (forestAllowed H G none).Nonempty := by exact forest_allowed_root_nonempty _ hne
  have hPos := forest_labelings_pos_of_allowed H G hH t none hP
  have hNorm := forest_mark_sum_one H G t none (i tag) hPos
  have hQ (x : I) : 0≤q x := by
    apply sum_nonneg
    intro y hy
    apply sum_nonneg
    intro z hz
    apply mul_nonneg
    · apply mul_nonneg
      · unfold K forestAdjMatrix
        split <;> split <;> norm_num
      · unfold μ forestMarkProb
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · unfold μ forestMarkProb
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hAlias : q tag≤atom := by
    have hT : q tag=∑ y∈H,μ (i tag) y*μ (j tag) y := by
      unfold q K
      simp only [ite_true]
      apply sum_congr rfl
      intro y hy
      simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,hy,ite_true]
    rw [hT]
    calc
      _ ≤ ∑ y∈H,μ (i tag) y*atom := sum_le_sum (fun y hy=>
        mul_le_mul_of_nonneg_left (hAtom y hy) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      _ = _ := by rw [←sum_mul,hNorm,one_mul]
  have hOthers (x : I) (hx : x∈J.toFinset.erase tag) : q x≤p := by
    have hNe := (mem_erase.mp hx).1
    have hh := hEdge x (List.mem_toFinset.mp (mem_erase.mp hx).2) hNe
    refine le_trans ?_ hh
    apply le_of_eq
    unfold q K
    simp only [hNe,ite_false]
    apply sum_congr rfl
    intro y hy
    apply sum_congr rfl
    intro z hz
    ring
  have hProd : ∏ x∈J.toFinset.erase tag,q x≤p^(J.length-1) := by
    rw [←List.toFinset_card_of_nodup hJ,←card_erase_of_mem hmem,←Finset.prod_const]
    exact prod_le_prod₀ (fun x _=>hQ x) hOthers
  rw [mul_comm atom]
  exact mul_le_mul hProd hAlias (hQ tag) (pow_nonneg hp _)
end
end JSP960.CriticalQuery.FixedSample
