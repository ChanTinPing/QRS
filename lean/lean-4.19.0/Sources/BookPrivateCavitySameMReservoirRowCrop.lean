module

public import BookPrivateCavitySameMReservoirPositivePins
public import BookPrivateCavitySameMReservoirEntropyScale
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem crossing_crop_budget (L H : Finset (Sym2 V)) (S : Finset V) :
    (crossingSet L physicalU physicalV S).card≤
      (crossingSet (L\H) physicalU physicalV S).card+(crossingSet H physicalU physicalV S).card := by
  have h : crossingSet L physicalU physicalV S ⊆
      crossingSet (L\H) physicalU physicalV S∪crossingSet H physicalU physicalV S := by
    intro e he
    obtain ⟨hL,hcross⟩ := Finset.mem_filter.mp he
    by_cases hH : e∈H
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hH,hcross⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hL,hH⟩,hcross⟩)
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

omit [Fintype V] in
theorem noncross_crop_budget (L H : Finset (Sym2 V)) (S : Finset V) :
    (L\crossingSet L physicalU physicalV S).card ≤
      ((L\H)\crossingSet (L\H) physicalU physicalV S).card+H.card := by
  have h : L\crossingSet L physicalU physicalV S ⊆
      ((L\H)\crossingSet (L\H) physicalU physicalV S)∪H := by
    intro e he
    obtain ⟨hL,hn⟩ := Finset.mem_sdiff.mp he
    by_cases hH : e∈H
    · exact Finset.mem_union_right _ hH
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hL,hH⟩,fun hc => hn (Finset.mem_filter.mpr ⟨hL,(Finset.mem_filter.mp hc).2⟩)⟩)
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

omit [Fintype V] in
theorem rowReservoir_inter_eq (L : Finset (Sym2 V)) (X Y : RowState V) :
    rowReservoir L X.1 X.2∩rowReservoir L Y.1 Y.2 =
      L\(pinnedRowForbidden X.1 X.2∪pinnedRowForbidden Y.1 Y.2) := by
  ext e
  simp only [rowReservoir,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_union]
  tauto

theorem row_intersection_crop_geometries (L : Finset (Sym2 V)) (X Y : RowState V) (d : ℕ)
    (hx₁ : X.1.card≤d) (hx₂ : X.2.card≤d) (hy₁ : Y.1.card≤d) (hy₂ : Y.2.card≤d)
    (B C : ℝ)
    (hCross : ∀ S : Finset V, B*((min S.card (Fintype.card V-S.card):ℕ):ℝ) ≤
       ((crossingSet L physicalU physicalV S).card:ℝ))
    (hNon : ∀ S : Finset V,C≤((L\crossingSet L physicalU physicalV S).card:ℝ)) :
    let H := rowReservoir L X.1 X.2∩rowReservoir L Y.1 Y.2
    L.card≤H.card+4*d^2 ∧
    (∀ S : Finset V,(B-4*d)*((min S.card (Fintype.card V-S.card):ℕ):ℝ)≤
      ((crossingSet H physicalU physicalV S).card:ℝ)) ∧
    (∀ S : Finset V,C-4*(d:ℝ)^2≤((H\crossingSet H physicalU physicalV S).card:ℝ)) := by
  dsimp only
  rw [rowReservoir_inter_eq]
  let P := pinnedRowForbidden X.1 X.2∪pinnedRowForbidden Y.1 Y.2
  have hb₁ := pinnedForbidden_total_cap X.1 X.2
  have hb₂ := pinnedForbidden_total_cap Y.1 Y.2
  have hP : P.card≤4*d^2 := by
    have h1 := Nat.pow_le_pow_left hx₁ 2
    have h2 := Nat.pow_le_pow_left hx₂ 2
    have h3 := Nat.pow_le_pow_left hy₁ 2
    have h4 := Nat.pow_le_pow_left hy₂ 2
    have hh : P.card≤(pinnedRowForbidden X.1 X.2).card+(pinnedRowForbidden Y.1 Y.2).card := Finset.card_union_le _ _
    omega
  change L.card≤(L\P).card+4*d^2 ∧ _ ∧ _
  constructor
  · have hUnion := Finset.card_sdiff_add_card_inter L P
    have hI := (Finset.card_le_card (Finset.inter_subset_right : L∩P⊆P)).trans hP
    omega
  constructor
  · intro S
    let s := min S.card (Fintype.card V-S.card)
    have hC := crossing_crop_budget L P S
    have hD₁ := pinnedForbidden_cross_cap X.1 X.2 S
    have hD₂ := pinnedForbidden_cross_cap Y.1 Y.2 S
    have hP' : (crossingSet P physicalU physicalV S).card≤s*(4*d) := by
      have he : crossingSet P physicalU physicalV S =
          crossingSet (pinnedRowForbidden X.1 X.2) physicalU physicalV S∪
          crossingSet (pinnedRowForbidden Y.1 Y.2) physicalU physicalV S := by
        exact Finset.filter_union _ _ _
      rw [he]
      refine (Finset.card_union_le _ _).trans ?_
      calc
        _ ≤ s*(X.1.card+X.2.card)+s*(Y.1.card+Y.2.card) := Nat.add_le_add hD₁ hD₂
        _ = s*(X.1.card+X.2.card+(Y.1.card+Y.2.card)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hC' : ((crossingSet L physicalU physicalV S).card:ℝ)≤
        ((crossingSet (L\P) physicalU physicalV S).card:ℝ)+(s:ℝ)*(4*d) := by
      exact_mod_cast hC.trans (Nat.add_le_add_left hP' _)
    have h := hCross S
    change B*(s:ℝ)≤_ at h
    change (B-4*d)*(s:ℝ)≤_
    nlinarith
  · intro S
    have hC := noncross_crop_budget L P S
    have hC' : ((L\crossingSet L physicalU physicalV S).card:ℝ) ≤
        (((L\P)\crossingSet (L\P) physicalU physicalV S).card:ℝ)+4*(d:ℝ)^2 := by
      exact_mod_cast hC.trans (Nat.add_le_add_left hP _)
    have h := hNon S
    linarith

end JSP960.BookPrivateCavity.SameM.Reservoir

