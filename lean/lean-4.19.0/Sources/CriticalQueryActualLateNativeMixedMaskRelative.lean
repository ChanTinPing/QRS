module

public import CriticalQueryActualLateNativeMixedMaskBase
public import CriticalQueryActualLateNativeRelativeVetoBase
@[expose] public section

/-! An arbitrary deterministic query mask only pays for triangles
crossing its visible/hidden boundary. The much larger pure-hidden
triangle veto can have tiny probability, but cancels exactly. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeMixedMaskExponent (R : Finset V) (M : Finset (Finset V)) (q : ℝ) : ℝ :=
  2*((nativeMixedMaskTriangleRoster R M).card:ℝ)*(6*(R.card:ℝ)*q^5+q^4)/(1-q^3)

set_option maxHeartbeats 1900000 in
omit [Fintype V] in
theorem native_two_mask_janson_row_bound (R : Finset V) (M : Finset (Finset V))
    (q : ℝ) (hq : 0≤q) (h1 : q<1) (i : Bool×Finset V)
    (hi : i∈maskedTwoTriangleRoster R M) :
    let S := maskedTwoTriangleRoster R M
    let F := maskedLayerTriangle M
    ∑ j∈(S.erase i).filter (fun j=>¬Disjoint (F i) (F j)),q^(F i∪F j).card/(1-q^(F i).card)≤
      (6*(R.card:ℝ)*q^5+q^4)/(1-q^3) := by
  classical
  dsimp only
  let S := maskedTwoTriangleRoster R M
  let F := maskedLayerTriangle M
  let c := 1-q^3
  let N (i : Bool×Finset V) := (S.erase i).filter (fun j=>¬Disjoint (F i) (F j))
  have hc : 0<c := sub_pos.mpr (pow_lt_one₀ hq h1 (by norm_num))
  have hT {i : Bool×Finset V} (hi : i∈S) : i.2∈triangleRoster R :=
    (mem_product.mp (mem_filter.mp hi).1).2
  have hF i (hi : i∈S) : (F i).card=3 := masked_layer_triangle_card M i (hT hi)
  change ∑ j∈N i,q^(F i∪F j).card/(1-q^(F i).card)≤(6*(R.card:ℝ)*q^5+q^4)/c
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


set_option maxHeartbeats 1700000 in
theorem native_mixed_mask_normalizers (R : Finset V) (M : Finset (Finset V))
    (q : ℝ) (hq : 0≤q) (h1 : q<1) :
    let A := bitField (E:=↥M) q hq h1.le
    let B := bitField (E:={e : Finset V // e∉M}) q hq h1.le
    let C := nativeMaskedOkBool R M
    twoReplicas A B C*eventProb A (nativeVisibleMaskGood R M)≤
      (oneReplica A B C)^2*Real.exp (nativeMixedMaskExponent R M q) := by
  classical
  dsimp only
  let A := bitField (E:=↥M) q hq h1.le
  let B := bitField (E:={e : Finset V // e∉M}) q hq h1.le
  let C := nativeMaskedOkBool R M
  let μ := oneReplica A B C
  let s := twoReplicas A B C
  let v := eventProb A (nativeVisibleMaskGood R M)
  let h := eventProb B (nativeHiddenMaskGood R M)
  let S := nativeMixedMaskTriangleRoster R M
  let K := nativePureMaskTriangleRoster R M
  let S₂ := nativeLayerMixedMaskTriangleRoster R M
  let K₂ := nativeLayerPureMaskTriangleRoster R M
  let F := maskedTwoTriangleRoster R M
  let J := nativeMixedMaskExponent R M q
  let a := 1-q^3
  have ha : 0<a := sub_pos.mpr (pow_lt_one₀ hq h1 (by norm_num))
  obtain ⟨hKS,he⟩ := native_mask_triangle_roster_partition R M
  obtain ⟨hKS₂,he₂⟩ := native_layer_mask_triangle_roster_partition R M
  have hK : K⊆triangleRoster R := by rw [←he]; exact subset_union_left
  have hS : S⊆triangleRoster R := by rw [←he]; exact subset_union_right
  have hK₂ : K₂⊆F := by unfold F; rw [←he₂]; exact subset_union_left
  have hS₂ : S₂⊆F := by unfold F; rw [←he₂]; exact subset_union_right
  have hμ : a^S.card*(v*h)≤μ := by
    have h := (native_bitfield_relative_veto_over_base (triangleRoster R) K S triangleMask q hq h1 hK hS hKS
      (fun i hi=>by rw [triangleMask_card hi]; decide)).1
    rw [show (∏ i∈S,(1-q^(triangleMask i).card))=a^S.card from by
      rw [show (∏ i∈S,(1-q^(triangleMask i).card))=(∏ _i∈S,a) from
        prod_congr rfl (fun i hi=>by rw [triangleMask_card (hS hi)]),prod_const],he] at h
    unfold μ A B C
    rw [native_one_replica_masked_reference]
    rw [native_one_mask_pure_normalizer_product R M q hq h1.le] at h
    exact h
  have hS₂card : S₂.card=2*S.card := by
    unfold S₂ nativeLayerMixedMaskTriangleRoster
    rw [card_product,card_univ,Fintype.card_bool]
  have hS2base : s≤a^S₂.card*(v*h^2)*Real.exp J := by
    have hcard {i : Bool×Finset V} (hi : i∈F) :
        (maskedLayerTriangle M i).card=3 := masked_layer_triangle_card M i
      (mem_product.mp (mem_filter.mp hi).1).2
    have h := (native_bitfield_relative_veto_over_base F K₂ S₂ (maskedLayerTriangle M) q hq h1
      hK₂ hS₂ hKS₂ (fun i hi=>by rw [hcard hi]; decide)).2
    rw [show (∏ i∈S₂,(1-q^(maskedLayerTriangle M i).card))=a^S₂.card from by
      rw [show (∏ i∈S₂,(1-q^(maskedLayerTriangle M i).card))=(∏ _i∈S₂,a) from
        prod_congr rfl (fun i hi=>by rw [hcard (hS₂ hi)]),prod_const],he₂] at h
    unfold s A B C
    rw [native_two_replicas_masked_reference]
    rw [native_two_mask_pure_normalizer_product R M q hq h1.le] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg ha.le _) (mul_nonneg (eventProb_nonneg _ _) (sq_nonneg _)))
    rw [Real.exp_le_exp]
    calc
      _ ≤ ∑ i∈S₂,(6*(R.card:ℝ)*q^5+q^4)/a :=
        sum_le_sum (fun i hi=>native_two_mask_janson_row_bound R M q hq h1 i (hS₂ hi))
      _ = J := by
        rw [sum_const,nsmul_eq_mul,hS₂card,Nat.cast_mul,Nat.cast_ofNat]
        unfold J nativeMixedMaskExponent a S
        ring
  have hv : 0≤v := eventProb_nonneg _ _
  have hh : 0≤h := eventProb_nonneg _ _
  have hePow : a^S₂.card=(a^S.card)^2 := by rw [hS₂card,mul_comm,pow_mul]
  change s*v≤μ^2*Real.exp J
  calc
    _ ≤ (a^S₂.card*(v*h^2)*Real.exp J)*v :=
      mul_le_mul_of_nonneg_right hS2base hv
    _ = (a^S.card*(v*h))^2*Real.exp J := by rw [hePow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (pow_nonneg ha.le _) (mul_nonneg hv hh)) hμ 2) (Real.exp_pos _).le

#print axioms native_mixed_mask_normalizers
end
end JSP960.CriticalQuery.FixedSample
