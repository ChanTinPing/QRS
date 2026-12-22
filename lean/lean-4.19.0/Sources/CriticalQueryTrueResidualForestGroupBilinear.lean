module

public import CriticalQueryTrueResidualForestLiftPairCentered
public import CriticalQueryTrueResidualForestLiftPairScalar
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {R B C : Type*} [Fintype R] [Fintype B] [Fintype C] [DecidableEq C] [DecidableEq B]

def forestLinkGroupSum (κ : R→C) (f : R→ℝ) (c : C) : ℝ :=
  ∑ i,if κ i=c then f i else 0

theorem forest_link_group_sum_total (κ : R→C) (f : R→ℝ) :
    (∑ c,forestLinkGroupSum κ f c)=∑ i,f i := by
  unfold forestLinkGroupSum
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp

theorem forest_link_double_group_product (κ : R→C) (f g : R→ℝ) :
    (∑ c,forestLinkGroupSum κ f c*forestLinkGroupSum κ g c) =
      ∑ i,∑ j,if κ i=κ j then f i*g j else 0 := by
  unfold forestLinkGroupSum
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : κ i=κ j
  · calc
      _ = ∑ c : C,if κ i=c then f i*g j else 0 := by
        apply sum_congr rfl
        intro c _
        by_cases hc : κ i=c <;> simp [hc,←h]
      _ = _ := by simp [h]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro c _
    by_cases hi : κ i=c
    · have hj : κ j≠c := by
        intro he
        exact h (hi.trans he.symm)
      simp [hi,hj]
    · simp [hi]

def forestTwoBlockPairWeight (κ : R→C) (w₀ w₁ w₂ : ℝ) : (R⊕B)→(R⊕B)→ℝ
  | .inl i,.inl j => if κ i=κ j then 0 else w₂
  | .inr a,.inr b => if a=b then 0 else w₀
  | .inl _,.inr _ => w₁
  | .inr _,.inl _ => w₁

omit [Fintype R] [Fintype B] [Fintype C] in
theorem forest_two_block_weight_symm (κ : R→C) (w₀ w₁ w₂ : ℝ) (x y : R⊕B) :
    forestTwoBlockPairWeight κ w₀ w₁ w₂ x y=forestTwoBlockPairWeight κ w₀ w₁ w₂ y x := by
  cases x <;> cases y <;> simp [forestTwoBlockPairWeight,eq_comm]

theorem forest_two_block_group_bilinear (κ : R→C) (w₀ w₁ w₂ : ℝ) (f g : R⊕B→ℝ) :
    (∑ x,∑ y,forestTwoBlockPairWeight κ w₀ w₁ w₂ x y*f x*g y) =
      forestPairBilin w₀ w₁ w₂ (forestLinkGroupSum κ (f∘Sum.inl))
        (forestLinkGroupSum κ (g∘Sum.inl)) (f∘Sum.inr) (g∘Sum.inr) := by
  unfold forestPairBilin
  rw [forest_link_group_sum_total,forest_link_group_sum_total,forest_link_double_group_product]
  simp only [Fintype.sum_sum_type,forestTwoBlockPairWeight,sum_add_distrib,Function.comp_apply]
  have hr (i j : R) :
      (if κ i=κ j then 0 else w₂)*f (.inl i)*g (.inl j)=
        w₂*(f (.inl i)*g (.inl j)-(if κ i=κ j then f (.inl i)*g (.inl j) else 0)) := by
    split_ifs <;> ring
  have hb (i j : B) :
      (if i=j then 0 else w₀)*f (.inr i)*g (.inr j)=
        w₀*(f (.inr i)*g (.inr j)-(if i=j then f (.inr i)*g (.inr j) else 0)) := by
    split_ifs <;> ring
  simp only [hr,hb,←mul_sum,←sum_mul,sum_sub_distrib,mul_sub]
  have hId (i : B) : (∑ j,if i=j then f (.inr i)*g (.inr j) else 0)=f (.inr i)*g (.inr i) := by
    rw [sum_ite_eq _ _ _]
    simp
  simp only [hId]
  ring

end
end JSP960.CriticalQuery.Predictable
