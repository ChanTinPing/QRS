module

public import CriticalQueryActualLateNativeLayerMaskGeometry
public import CriticalQueryActualLateNativeWeightedVeto
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem masked_two_triangle_roster_card (R : Finset V) (M : Finset (Finset V)) :
    (maskedTwoTriangleRoster R M).card=(triangleRoster R).card+
      ((triangleRoster R).card-(maskedVisibleTriangleRoster (triangleRoster R) M).card) := by
  classical
  let T := triangleRoster R
  let F := maskedVisibleTriangleRoster T M
  let X := ({false} : Finset Bool) ×ˢ T
  let Y := ({true} : Finset Bool) ×ˢ (T\F)
  have hXY : Disjoint X Y := by
    apply disjoint_left.mpr
    rintro ⟨b,t⟩ hx hy
    have hu := mem_singleton.mp (mem_product.mp hx).1
    have hv := mem_singleton.mp (mem_product.mp hy).1
    cases b <;> simp_all
  have hE : maskedTwoTriangleRoster R M=X∪Y := by
    ext i
    obtain ⟨b,t⟩:=i
    cases b <;> simp [maskedTwoTriangleRoster,X,Y,F,maskedVisibleTriangleRoster,T,mem_sdiff]
    tauto
  rw [hE,card_union_of_disjoint hXY,card_product,card_product,card_singleton,card_singleton,one_mul,one_mul]
  have hFT : F⊆T := filter_subset _ _
  rw [card_sdiff_of_subset hFT]

set_option maxHeartbeats 2300000 in
theorem native_two_masked_layer_avoidance_approx (R : Finset V) (M : Finset (Finset V))
    (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    let S := maskedTwoTriangleRoster R M
    let P := bitField (E:=MaskedLayers M) q hq h1
    let A := fun i=>allPresent (maskedLayerTriangle M i)
    |eventProb P (avoids A S)-(1-q^3)^S.card|≤
      (S.card:ℝ)*(6*(R.card:ℝ)*(q^5+q^6)+(q^4+q^6)) := by
  classical
  dsimp only
  let S := maskedTwoTriangleRoster R M
  let P := bitField (E:=MaskedLayers M) q hq h1
  let A := fun i=>allPresent (maskedLayerTriangle M i)
  let N := maskedLayerTriangleNeighbors R
  let c := (6*(R.card:ℝ)*(q^5+q^6)+(q^4+q^6))
  have hT (i : Bool×Finset V) (hi : i∈S) : i.2∈triangleRoster R :=
    (mem_product.mp (mem_filter.mp hi).1).2
  have hA i (hi : i∈S) : eventProb P (A i)=q^3 := by
    unfold A P
    rw [eventProb_all_present,masked_layer_triangle_card M i (hT i hi)]
  have hRow i (hi : i∈S) (U : Finset (Bool×Finset V)) (hU : U⊆S) (hU' : i∉U) :
      ∑ j∈U∩N i,vetoPairCost P A i j≤c := by
    let F := U∩N i
    let e (j : Bool×Finset V) := j.2=i.2
    have hLeft : (F.filter e).card≤1 := (card_le_card (filter_subset_filter _ inter_subset_right)).trans
      (masked_layer_near_equal_card R i)
    have hRight : (F.filter (fun j=>¬e j)).card≤6*R.card := (card_le_card (filter_subset_filter _ inter_subset_right)).trans
      (masked_layer_near_distinct_card (hT i hi))
    rw [←sum_filter_add_sum_filter_not (s:=F) e (vetoPairCost P A i)]
    have hp (j : Bool×Finset V) (hj : j∈F) :
        vetoPairCost P A i j≤(if e j then q^4+q^6 else q^5+q^6) := by
      have hjS := hU (mem_inter.mp hj).1
      have hjNe : j≠i := fun h=>hU' (h ▸ (mem_inter.mp hj).1)
      unfold vetoPairCost
      rw [hA i hi,hA j hjS,←pow_add]
      change eventProb P (fun w=>allPresent (maskedLayerTriangle M i) w∧
        allPresent (maskedLayerTriangle M j) w)+q^6≤_
      rw [allPresent_and,eventProb_all_present]
      have hPow {n m : ℕ} (hn : n≤m) : q^m≤q^n := by
        rw [show m=n+(m-n) by omega,pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hq _) (pow_le_one₀ hq h1)
      by_cases h : e j
      · rw [ite_eq_left h]
        exact add_le_add_left (hPow (masked_layer_union_same_base M i j hi hjS h hjNe)) _
      · rw [ite_eq_right h]
        exact add_le_add_left (hPow (masked_layer_union_distinct_base M i j (hT i hi) h (mem_inter.mp hj).2)) _
    have hL : (∑ j∈F.filter e,vetoPairCost P A i j)≤q^4+q^6 := by
      refine (sum_le_sum (fun j hj=>(hp j (mem_filter.mp hj).1).trans_eq (ite_eq_left (mem_filter.mp hj).2))).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hLeft) (by positivity)).trans_eq (one_mul _)
    have hR : (∑ j∈F.filter (fun j=>¬e j),vetoPairCost P A i j)≤6*(R.card:ℝ)*(q^5+q^6) := by
      refine (sum_le_sum (fun j hj=>(hp j (mem_filter.mp hj).1).trans_eq (ite_eq_right (mem_filter.mp hj).2))).trans ?_
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hRight
    exact (add_le_add hL hR).trans_eq (add_comm _ _)
  have hInd i (hi : i∈S) (U : Finset (Bool×Finset V)) (hU : U⊆S) (hU' : i∉U) :
      eventProb P (fun x=>A i x∧avoids A (U\N i) x)=eventProb P (A i)*eventProb P (avoids A (U\N i)) := by
    apply eventProb_disjoint_edge_families
    intro j hj
    obtain ⟨hjU,hjN⟩ := mem_sdiff.mp hj
    exact masked_layer_distinct_triangles_disjoint M i j (hT j (hU hjU))
      (fun h=>hU' (h ▸ hjU)) hjN
  have hh := veto_product_approx_weighted P A N S (fun _=>c) (fun _=>by unfold c; positivity) hRow hInd
  have hProd : (∏ i∈S,(1-eventProb P (A i)))=(1-q^3)^S.card := by
    rw [show (∏ i∈S,(1-eventProb P (A i)))=(∏ _i∈S,(1-q^3)) from
      prod_congr rfl (fun i hi=>by rw [hA i hi]),prod_const]
  rw [hProd,sum_const,nsmul_eq_mul] at hh
  exact hh

set_option maxHeartbeats 1700000 in
theorem native_visible_mask_avoidance_approx (R : Finset V) (M : Finset (Finset V))
    (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    let S := maskedVisibleTriangleRoster (triangleRoster R) M
    let P := bitField (E:=Finset V) q hq h1
    let A := fun (i : Finset V)=>allPresent (triangleMask i)
    |eventProb P (avoids A S)-(1-q^3)^S.card|≤
      (S.card:ℝ)*(3*(R.card:ℝ))*(q^5+q^6) := by
  classical
  dsimp only
  let S := maskedVisibleTriangleRoster (triangleRoster R) M
  let P := bitField (E:=Finset V) q hq h1
  let A := fun (i : Finset V)=>allPresent (triangleMask i)
  have hT {i : Finset V} (hi : i∈S) : i∈triangleRoster R := (mem_filter.mp hi).1
  have hA (i : Finset V) (hi : i∈S) : eventProb P (A i)=q^3 := by
    rw [eventProb_all_present,triangleMask_card (hT hi)]
  have hh := veto_product_approx P A (triangleNbrs R) S (q^5+q^6) (3*R.card)
    (by positivity) (fun i hi=>triangleNbrs_card (hT hi)) (by
      intro i hi j hj hN _
      have h : eventProb P (fun w=>A i w∧A j w)=q^5 := by
        rw [allPresent_and,eventProb_all_present,triangleMask_union_of_neighbors (hT hi) hN]
      rw [h,hA i hi,hA j hj]; ring_nf; exact le_rfl) (by
      intro i hi U hU hNi
      apply eventProb_disjoint_edge_families
      intro j hj
      by_contra hd
      obtain ⟨hjU,hjN⟩ := mem_sdiff.mp hj
      exact hjN (mem_filter.mpr ⟨hT (hU hjU),fun h=>hNi (h ▸ hjU),hd⟩))
  rw [show (∏ i∈S,(1-eventProb P (A i)))=(∏ _i∈S,(1-q^3)) from
    prod_congr rfl (fun i hi=>by rw [hA i hi]),prod_const,Nat.cast_mul,Nat.cast_ofNat] at hh
  exact hh

#print axioms native_two_masked_layer_avoidance_approx
#print axioms native_visible_mask_avoidance_approx
end
end JSP960.CriticalQuery.Reference
