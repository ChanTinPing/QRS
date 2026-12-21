module

public import BookPrivateCavitySameMStaticComponentPaths
public import BookPrivateCavitySameMColorCrossBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_far_tip_pairs_covered (A : V→V→Bool) (u v : V)
    (hSym : ∀ x y,A x y=A y x) (hLoop : ∀ x,A x x=false) (r : ℕ) :
    withinTipPairs A u v (physicalXorComp A u v hSym hLoop) \ xorNearPairs A u v r ⊆
      ((Finset.Ico (r+1) (Fintype.card V)).sigma (allSimpleXorPaths A u v)).image (xorEndpoints u v) := by
  classical
  intro s hs
  obtain ⟨hin,hNear⟩ := Finset.mem_sdiff.mp hs
  unfold withinTipPairs at hin
  have h := (Finset.mem_filter.mp hin).2
  obtain ⟨k,hk,hkN,w,hw,he⟩ := physicalXorComp_has_list_path A u v hSym hLoop s.1 s.2 h.1.2.2.2.2.2 h.2.2.2
  have hkr : r<k := by
    by_contra hkr
    exact hNear (Finset.mem_image.mpr ⟨⟨k,w⟩,Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk,Nat.le_of_not_gt hkr⟩,hw⟩,he⟩)
  exact Finset.mem_image.mpr ⟨⟨k,w⟩,Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hkr,hkN⟩,hw⟩,he⟩

theorem actual_far_tip_pair_weight_le_paths (A : V→V→Bool) (u v : V)
    (hSym : ∀ x y,A x y=A y x) (hLoop : ∀ x,A x x=false) (r : ℕ) (m : ℝ) :
    (∑ s∈withinTipPairs A u v (physicalXorComp A u v hSym hLoop) \ xorNearPairs A u v r,
      |globalTipWeight A u v m s|) ≤
      ∑ k∈Finset.Ico (r+1) (Fintype.card V),∑ w∈allSimpleXorPaths A u v k,
        |orderedXorPathWeight A u v m w| := by
  let T := (Finset.Ico (r+1) (Fintype.card V)).sigma (allSimpleXorPaths A u v)
  let p := xorEndpoints u v
  let W := fun s=>|globalTipWeight A u v m s|
  calc
    _ ≤ ∑ s∈T.image p,W s := Finset.sum_le_sum_of_subset_of_nonneg
      (actual_far_tip_pairs_covered A u v hSym hLoop r) (fun s _ _=>abs_nonneg _)
    _ ≤ ∑ j∈T,W (p j) := finset_sum_image_le_of_nonneg _ _ _ (fun _=>abs_nonneg _)
    _ = _ := Finset.sum_sigma _ _ _

end JSP960.BookPrivateCavity.SameM
