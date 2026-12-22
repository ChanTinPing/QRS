module

public import BookPrivateCavitySameMColorExact
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

def boolSign (b : Bool) : ℝ := if b then 1 else -1

theorem boolSign_not (b : Bool) : boolSign (!b)=-boolSign b := by cases b <;> norm_num [boolSign]

theorem boolSign_sq (b : Bool) : (boolSign b)^2=1 := by cases b <;> norm_num [boolSign]

noncomputable def colorChar (S : Finset I) (s : I → Bool) : ℝ := ∏ i ∈ S, boolSign (s i)

omit [Fintype I] in
def flipColor (i : I) : (I→Bool) ≃ (I→Bool) :=
  (show Function.Involutive (fun s : I→Bool => Function.update s i (!s i)) from by
    intro s
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp [Function.update_of_ne h]).toPerm _

omit [Fintype I] in
theorem colorChar_flip (S : Finset I) (s : I→Bool) (i : I) :
    colorChar S (flipColor i s)=(if i∈S then -1 else 1)*colorChar S s := by
  change (∏ j ∈ S,boolSign (Function.update s i (!s i) j)) =
    (if i∈S then -1 else 1) * ∏ j∈S,boolSign (s j)
  by_cases h : i∈S
  · rw [ite_eq_left h,←Finset.mul_prod_erase _ _ h,←Finset.mul_prod_erase _ _ h]
    simp only [Function.update_self,boolSign_not]
    have hp : (∏ j ∈ S.erase i,boolSign (Function.update s i (!s i) j)) =
      ∏ j ∈ S.erase i,boolSign (s j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hp]
    ring
  · rw [ite_eq_right h,one_mul]
    exact Finset.prod_congr rfl fun j hj => by
      have hji : j≠i := fun hji => h (hji ▸ hj)
      rw [Function.update_of_ne hji]

omit [Fintype I] [DecidableEq I] in
theorem colorChar_sq (S : Finset I) (s : I→Bool) : (colorChar S s)^2=1 := by
  unfold colorChar
  rw [← Finset.prod_pow]
  simp [boolSign_sq]

theorem colorChar_sum_cross (S T : Finset I) :
    (∑ s : I→Bool, colorChar S s*colorChar T s)=
      if S=T then (Fintype.card (I→Bool) : ℝ) else 0 := by
  by_cases h : S=T
  · subst T
    simp only [ite_true,←pow_two,colorChar_sq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  · rw [ite_eq_right h]
    have hi : ∃ i : I,(i∈S ∧ i∉T) ∨ (i∈T ∧ i∉S) := by
      by_contra hn
      apply h
      ext i
      exact ⟨fun hs => by
        by_contra ht
        exact hn ⟨i, Or.inl ⟨hs,ht⟩⟩,
        fun ht => by
          by_contra hs
          exact hn ⟨i, Or.inr ⟨ht,hs⟩⟩⟩
    obtain ⟨i,hi⟩ := hi
    have he := (flipColor i).sum_comp (fun s => colorChar S s*colorChar T s)
    have he' (s : I→Bool) :
        colorChar S (flipColor i s)*colorChar T (flipColor i s)=
        -(colorChar S s*colorChar T s) := by
      rw [colorChar_flip,colorChar_flip]
      rcases hi with ⟨hs,ht⟩ | ⟨ht,hs⟩ <;> simp [hs,ht]
    simp_rw [he',Finset.sum_neg_distrib] at he
    linarith

noncomputable def colorScore (C : Finset (Finset I)) (w : Finset I → ℝ) (s : I→Bool) : ℝ :=
  ∑ S∈C, w S*colorChar S s

theorem colorScore_sum_sq (C : Finset (Finset I)) (w : Finset I → ℝ) :
    (∑ s : I→Bool, (colorScore C w s)^2)=
       (Fintype.card (I→Bool) : ℝ)*(∑ S∈C,(w S)^2) := by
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
    (∑ s : I→Bool, ∑ T∈C,(w S*w T)*(colorChar S s*colorChar T s)) =
       (w S)^2*(Fintype.card (I→Bool) : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,colorChar_sum_cross]
    rw [Finset.sum_eq_single S (fun T _ hTS => by simp [Ne.symm hTS])
        (fun hS => (hS hs).elim)]
    simp [pow_two]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [hin S hS]
  ring

theorem colorScore_sum_zero (C : Finset (Finset I)) (w : Finset I → ℝ)
    (hC : ∅∉C) : (∑ s : I→Bool, colorScore C w s)=0 := by
  unfold colorScore
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro S hS
  rw [←Finset.mul_sum]
  have h : S≠∅ := fun h => hC (h ▸ hS)
  have hc := colorChar_sum_cross S ∅
  simp [h,colorChar] at hc ⊢
  exact Or.inr hc

theorem colorScore_tail (C : Finset (Finset I)) (w : Finset I → ℝ)
    (r : ℝ) (hr : 0<r) :
    ((Finset.univ.filter fun s : I→Bool => r≤|colorScore C w s|).card : ℝ) /
        (Fintype.card (I→Bool) : ℝ) ≤
      (∑ S∈C,(w S)^2)/r^2 := by
  have hN : (0:ℝ)<Fintype.card (I→Bool) := by exact_mod_cast Fintype.card_pos
  have hr2 : 0<r^2 := sq_pos_of_pos hr
  have hp (s : I→Bool) :
      (if r≤|colorScore C w s| then r^2 else 0)≤(colorScore C w s)^2 := by
    split
    · rename_i hh
      nlinarith [abs_nonneg (colorScore C w s),
        sq_abs (colorScore C w s),mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (abs_nonneg (colorScore C w s)) hr.le)]
    · positivity
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => hp s)
  rw [colorScore_sum_sq,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hsum
  apply (div_le_div_iff₀ hN hr2).mpr
  simpa [mul_comm] using hsum

end JSP960.BookPrivateCavity.SameM
