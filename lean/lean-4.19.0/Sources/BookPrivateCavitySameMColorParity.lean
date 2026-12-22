module

public import BookPrivateCavitySameMColorVariance
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem colorChar_is_sign (S : Finset I) (s : I → Bool) :
    colorChar S s=1 ∨ colorChar S s=-1 := by
  have h := colorChar_sq S s
  have h' : (colorChar S s-1)*(colorChar S s+1)=0 := by nlinarith
  rcases mul_eq_zero.mp h' with hp|hp
  · left; linarith
  · right; linarith

omit [Fintype I] [DecidableEq I] in
theorem parityIndicator_eq (O : Finset I) (s : I→Bool) (b : Bool) :
    (if colorChar O s=boolSign b then (1:ℝ) else 0)=(1+boolSign b * colorChar O s)/2 := by
  rcases colorChar_is_sign O s with h|h <;> cases b <;> norm_num [h,boolSign]

theorem colorChar_sum_triple_zero (O S T : Finset I) (h : S.card+T.card<O.card) :
    (∑ s : I→Bool, colorChar O s*colorChar S s*colorChar T s)=0 := by
  have hi : ∃ i ∈ O, i ∉ S ∪ T := by
    by_contra hn
    have hle : O ⊆ S ∪ T := fun i hi => by
      by_contra hn'
      exact hn ⟨i,hi,hn'⟩
    exact (not_lt_of_ge ((Finset.card_le_card hle).trans (Finset.card_union_le _ _))) h
  obtain ⟨i,hi,hi'⟩ := hi
  have hs : i∉S := fun hm => hi' (Finset.mem_union_left _ hm)
  have ht : i∉T := fun hm => hi' (Finset.mem_union_right _ hm)
  have he := (flipColor i).sum_comp (fun s => colorChar O s*colorChar S s*colorChar T s)
  have hp (s : I→Bool) :
      colorChar O (flipColor i s)*colorChar S (flipColor i s)*colorChar T (flipColor i s) =
        -(colorChar O s*colorChar S s*colorChar T s) := by
    rw [colorChar_flip,colorChar_flip,colorChar_flip]
    simp [hi,hs,ht]
  simp_rw [hp,Finset.sum_neg_distrib] at he
  linarith

theorem colorChar_parity_cross (O S T : Finset I) (b : Bool)
    (h : S.card+T.card<O.card) :
    (∑ s : I→Bool, (if colorChar O s=boolSign b then 1 else 0)*colorChar S s*colorChar T s) =
      (if S=T then (Fintype.card (I→Bool) : ℝ)/2 else 0) := by
  simp_rw [parityIndicator_eq]
  have he (s : I→Bool) :
    ((1+boolSign b*colorChar O s)/2)*colorChar S s*colorChar T s =
      (1/2)*(colorChar S s*colorChar T s) +(boolSign b/2)*(colorChar O s*colorChar S s*colorChar T s) := by ring
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum,colorChar_sum_triple_zero O S T h,
    colorChar_sum_cross]
  split <;> ring

noncomputable def parityColorings (O : Finset I) (b : Bool) : Finset (I→Bool) :=
  Finset.univ.filter (fun s => colorChar O s=boolSign b)

theorem parityColorings_card_real (O : Finset I) (b : Bool) (h : 0<O.card) :
    ((parityColorings O b).card : ℝ)=(Fintype.card (I→Bool) : ℝ)/2 := by
  have h0 : ((∅ : Finset I).card)+((∅ : Finset I).card)<O.card := by simpa using h
  have he := colorChar_parity_cross O ∅ ∅ b h0
  have hEmpty (s : I→Bool) : colorChar (∅ : Finset I) s = 1 := by simp [colorChar]
  simp only [hEmpty,mul_one,ite_true] at he
  have hc : (∑ s : I→Bool, if colorChar O s = boolSign b then (1:ℝ) else 0) =
      ((parityColorings O b).card:ℝ) :=
    Finset.sum_boole (fun s : I→Bool => colorChar O s = boolSign b) Finset.univ
  exact hc.symm.trans he

theorem colorChar_parity_cross_sum (O S T : Finset I) (b : Bool)
    (h : S.card+T.card<O.card) :
    (∑ s ∈ parityColorings O b,colorChar S s*colorChar T s) =
      if S=T then ((parityColorings O b).card : ℝ) else 0 := by
  rw [parityColorings_card_real O b (by omega)]
  have he := colorChar_parity_cross O S T b h
  have hp (s : I→Bool) :
    ((if colorChar O s=boolSign b then 1 else 0)*colorChar S s*colorChar T s) =
    if colorChar O s=boolSign b then colorChar S s*colorChar T s else 0 := by split <;> simp
  simp_rw [hp,←Finset.sum_filter] at he
  exact he

theorem colorScore_parity_sum_sq (O : Finset I) (b : Bool)
    (C : Finset (Finset I)) (w : Finset I → ℝ)
    (hO : 5≤O.card) (hC : ∀ S∈C,S.card≤2) :
    (∑ s ∈ parityColorings O b,(colorScore C w s)^2)=
       ((parityColorings O b).card : ℝ)*(∑ S∈C,(w S)^2) := by
  have hp (s : I→Bool) : (colorScore C w s)^2 =
    ∑ S∈C,∑ T∈C,(w S*w T)*(colorChar S s*colorChar T s) := by
    unfold colorScore
    rw [pow_two,Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    ring
  simp_rw [hp]
  rw [Finset.sum_comm]
  have hin (S : Finset I) (hs : S∈C) :
    (∑ s ∈ parityColorings O b, ∑ T∈C,(w S*w T)*(colorChar S s*colorChar T s)) =
       (w S)^2*((parityColorings O b).card : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
    have ht (T : Finset I) (hT : T∈C) := colorChar_parity_cross_sum O S T b (by
      have a := hC S hs
      have c := hC T hT
      omega)
    rw [Finset.sum_eq_single S (fun T hT hTS => by simp [ht T hT,Ne.symm hTS])
        (fun hS => (hS hs).elim)]
    simp [ht S hs,pow_two]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [hin S hS]
  ring

theorem colorScore_parity_sum_zero (O : Finset I) (b : Bool)
    (C : Finset (Finset I)) (w : Finset I → ℝ)
    (hO : 5≤O.card) (hC : ∀ S∈C,S.card≤2) (he : ∅∉C) :
    (∑ s ∈ parityColorings O b, colorScore C w s)=0 := by
  unfold colorScore
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro S hS
  rw [←Finset.mul_sum]
  have h : S≠∅ := fun h => he (h ▸ hS)
  have hh : S.card+(∅ : Finset I).card<O.card := by
    rw [Finset.card_empty,add_zero]
    exact (hC _ hS).trans_lt (by omega)
  have hc := colorChar_parity_cross_sum O S ∅ b hh
  simp [h,colorChar] at hc ⊢
  exact Or.inr hc

theorem colorScore_parity_tail (O : Finset I) (b : Bool)
    (C : Finset (Finset I)) (w : Finset I → ℝ)
    (hO : 5≤O.card) (hC : ∀ S∈C,S.card≤2) (r : ℝ) (hr : 0<r) :
    (((parityColorings O b).filter fun s => r≤|colorScore C w s|).card : ℝ) /
        ((parityColorings O b).card : ℝ) ≤
      (∑ S∈C,(w S)^2)/r^2 := by
  have hN : 0<((parityColorings O b).card : ℝ) := by
    rw [parityColorings_card_real O b (by omega)]
    have hN : (0:ℝ)<Fintype.card (I→Bool) := by exact_mod_cast Fintype.card_pos
    positivity
  have hr2 : 0<r^2 := sq_pos_of_pos hr
  have hp (s : I→Bool) :
      (if r≤|colorScore C w s| then r^2 else 0)≤(colorScore C w s)^2 := by
    split
    · rename_i hh
      nlinarith [abs_nonneg (colorScore C w s), sq_abs (colorScore C w s),
        mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (abs_nonneg (colorScore C w s)) hr.le)]
    · positivity
  have hsum := Finset.sum_le_sum (s:=parityColorings O b) (fun s _ => hp s)
  rw [colorScore_parity_sum_sq O b C w hO hC,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hsum
  apply (div_le_div_iff₀ hN hr2).mpr
  simpa [mul_comm] using hsum

end JSP960.BookPrivateCavity.SameM
