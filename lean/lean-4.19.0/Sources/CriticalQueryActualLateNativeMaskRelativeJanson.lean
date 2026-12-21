module

public import CriticalQueryActualLateNativeLayerMaskVeto
public import CriticalQueryReferenceERTriangleVeto
public import CriticalQueryTrueResidualForestRelativeJanson
@[expose] public section

/-! Relative normalizer costs do not divide by the potentially tiny
triangle-free probability of a growing block. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeMaskHingeExponent (R : Finset V) (q : ℝ) : ℝ :=
    ((triangleRoster R).card:ℝ)*(15*(R.card:ℝ)*q^5+2*q^4)/(1-q^3)

set_option maxHeartbeats 2100000 in
theorem native_mask_relative_two_avoidance (R : Finset V) (M : Finset (Finset V))
    (q : ℝ) (hq : 0≤q) (h1 : q<1) :
    let S := maskedTwoTriangleRoster R M
    let P := bitField (E:=MaskedLayers M) q hq h1.le
    let A := fun i=>allPresent (maskedLayerTriangle M i)
    eventProb P (avoids A S)≤(1-q^3)^S.card*Real.exp
      ((S.card:ℝ)*(6*(R.card:ℝ)*q^5+q^4)/(1-q^3)) := by
  classical
  dsimp only
  let S := maskedTwoTriangleRoster R M
  let P := bitField (E:=MaskedLayers M) q hq h1.le
  let F := maskedLayerTriangle M
  let A := fun i=>allPresent (F i)
  let c := 1-q^3
  have hc : 0<c := sub_pos.mpr (pow_lt_one₀ hq h1 (by norm_num))
  have hT {i : Bool×Finset V} (hi : i∈S) : i.2∈triangleRoster R :=
    (mem_product.mp (mem_filter.mp hi).1).2
  have hF i (hi : i∈S) : (F i).card=3 := masked_layer_triangle_card M i (hT hi)
  have h := (forest_bitfield_relative_janson S F q hq h1 (fun i hi=>by rw [hF i hi]; decide)).2
  have hProd : (∏ i∈S,(1-q^(F i).card))=c^S.card := by
    rw [show (∏ i∈S,(1-q^(F i).card))=(∏ _i∈S,c) from
      prod_congr rfl (fun i hi=>by rw [hF i hi]),prod_const]
  rw [hProd] at h
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc.le _)
  rw [Real.exp_le_exp]
  let N (i : Bool×Finset V) := (S.erase i).filter (fun j=>¬Disjoint (F i) (F j))
  have hRow (i : Bool×Finset V) (hi : i∈S) :
      ∑ j∈N i,q^(F i∪F j).card/(1-q^(F i).card)≤(6*(R.card:ℝ)*q^5+q^4)/c := by
    rw [hF i hi,←sum_div]
    apply div_le_div_of_nonneg_right _ hc.le
    let same (j : Bool×Finset V) := j.2=i.2
    have hN : N i⊆maskedLayerTriangleNeighbors R i := by
      intro j hj
      have hjS := mem_of_mem_erase (mem_filter.mp hj).1
      have hNe := ne_of_mem_erase (mem_filter.mp hj).1
      by_contra hn
      exact (mem_filter.mp hj).2 (masked_layer_distinct_triangles_disjoint M i j (hT hjS) hNe hn)
    have hL : ((N i).filter same).card≤1 :=
      (card_le_card (filter_subset_filter _ hN)).trans (masked_layer_near_equal_card R i)
    have hR : ((N i).filter (fun j=>¬same j)).card≤6*R.card :=
      (card_le_card (filter_subset_filter _ hN)).trans (masked_layer_near_distinct_card (hT hi))
    have hPow {n m : ℕ} (hn : n≤m) : q^m≤q^n := by
      rw [show m=n+(m-n) by omega,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hq _) (pow_le_one₀ hq h1.le)
    rw [←sum_filter_add_sum_filter_not (s:=N i) same (fun j=>q^(F i∪F j).card)]
    have hA : (∑ j∈(N i).filter same,q^(F i∪F j).card)≤q^4 := by
      refine (sum_le_sum (g:=fun _=>q^4) (fun j hj=>?_)).trans ?_
      · have hJ := (mem_filter.mp hj).1
        exact hPow (masked_layer_union_same_base M i j hi (mem_of_mem_erase (mem_filter.mp hJ).1)
          (mem_filter.mp hj).2 (ne_of_mem_erase (mem_filter.mp hJ).1))
      · rw [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (pow_nonneg hq 4)).trans_eq (one_mul _)
    have hB : (∑ j∈(N i).filter (fun j=>¬same j),q^(F i∪F j).card)≤6*(R.card:ℝ)*q^5 := by
      refine (sum_le_sum (g:=fun _=>q^5) (fun j hj=>?_)).trans ?_
      · exact hPow (masked_layer_union_distinct_base M i j (hT hi) (mem_filter.mp hj).2 (hN (mem_filter.mp hj).1))
      · rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq 5)
        exact_mod_cast hR
    exact (add_le_add hA hB).trans_eq (add_comm _ _)
  calc
    _ ≤ ∑ i∈S,(6*(R.card:ℝ)*q^5+q^4)/c := sum_le_sum hRow
    _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold c S; ring

set_option maxHeartbeats 1800000 in
theorem native_mask_relative_visible_avoidance (R : Finset V) (M : Finset (Finset V))
    (q : ℝ) (hq : 0≤q) (h1 : q<1) :
    let S := maskedVisibleTriangleRoster (triangleRoster R) M
    let P := bitField (E:=Finset V) q hq h1.le
    eventProb P (avoids (fun i=>allPresent (triangleMask i)) S)≤(1-q^3)^S.card*Real.exp
      ((S.card:ℝ)*(3*(R.card:ℝ)*q^5)/(1-q^3)) := by
  classical
  dsimp only
  let S := maskedVisibleTriangleRoster (triangleRoster R) M
  let c := 1-q^3
  have hc : 0<c := sub_pos.mpr (pow_lt_one₀ hq h1 (by norm_num))
  have hT {i : Finset V} (hi : i∈S) : i∈triangleRoster R := (mem_filter.mp hi).1
  have hF i (hi : i∈S) : (triangleMask i).card=3 := triangleMask_card (hT hi)
  have h := (forest_bitfield_relative_janson S triangleMask q hq h1 (fun i hi=>by rw [hF i hi]; decide)).2
  have hProd : (∏ i∈S,(1-q^(triangleMask i).card))=c^S.card := by
    rw [show (∏ i∈S,(1-q^(triangleMask i).card))=(∏ _i∈S,c) from
      prod_congr rfl (fun i hi=>by rw [hF i hi]),prod_const]
  rw [hProd] at h
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc.le _)
  rw [Real.exp_le_exp]
  let N (i : Finset V) := (S.erase i).filter (fun j=>¬Disjoint (triangleMask i) (triangleMask j))
  have hRow (i : Finset V) (hi : i∈S) :
      ∑ j∈N i,q^(triangleMask i∪triangleMask j).card/(1-q^(triangleMask i).card)≤
        (3*(R.card:ℝ)*q^5)/c := by
    rw [hF i hi,←sum_div]
    apply div_le_div_of_nonneg_right _ hc.le
    have hN : N i⊆triangleNbrs R i := by
      intro j hj
      obtain ⟨hjE,hE⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hT (mem_of_mem_erase hjE),ne_of_mem_erase hjE,hE⟩
    have hh : (∑ j∈N i,q^(triangleMask i∪triangleMask j).card)=(N i).card*q^5 := by
      rw [show (∑ j∈N i,q^(triangleMask i∪triangleMask j).card)=(∑ _j∈N i,q^5) from
        sum_congr rfl (fun j hj=>by rw [triangleMask_union_of_neighbors (hT hi) (hN hj)]),sum_const,nsmul_eq_mul]
    rw [hh]
    have hb := (card_le_card hN).trans (triangleNbrs_card (hT hi))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (pow_nonneg hq 5)
  calc
    _ ≤ ∑ i∈S,(3*(R.card:ℝ)*q^5)/c := sum_le_sum hRow
    _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold c S; ring

theorem native_mask_relative_one_lower (R : Finset V) (q : ℝ) (hq : 0≤q) (h1 : q<1) :
    (1-q^3)^(triangleRoster R).card≤eventProb (bitField (E:=Finset V) q hq h1.le) (erTriangleFree R) := by
  have h := (forest_bitfield_relative_janson (triangleRoster R) triangleMask q hq h1
    (fun i hi=>by rw [triangleMask_card hi]; decide)).1
  rwa [show (∏ i∈triangleRoster R,(1-q^(triangleMask i).card))=
    (∏ _i∈triangleRoster R,(1-q^3)) from prod_congr rfl (fun i hi=>by rw [triangleMask_card hi]),prod_const] at h

#print axioms native_mask_relative_two_avoidance
#print axioms native_mask_relative_visible_avoidance
end
end JSP960.CriticalQuery.FixedSample
