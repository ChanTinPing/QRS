module

public import BookPrivateCavitySameMStaticRootBlockHost
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

noncomputable def spokeBit (r : I→Bool→V→Bool) (i : I) (b : Bool) (x : V) : ℝ :=
  if r i b x then 1 else 0

noncomputable def fourSpokeDroppedBudget (r : I→Bool→V→Bool) (i : I) : ℝ :=
  ∑ x,∑ y,
    (∑ a : Bool,∑ e : Bool,spokeBit r i a x*spokeBit r i e y)*
      (∑ j : I,if j=i then 0 else ∑ b : Bool,spokeBit r j b x*spokeBit r j b y)

omit [DecidableEq V] in
theorem dropped_error_le_four_positive_spokes (r : I→Bool→V→Bool) (i : I) :
    (∑ xy∈(xorRowsSupport (r i))×ˢ(xorRowsSupport (r i)),droppedRootWitnesses r i xy.1 xy.2) ≤
      fourSpokeDroppedBudget r i := by
  let R := xorRowsSupport (r i)
  have hone (x : V) (hx : x∈R) : (∑ a : Bool,spokeBit r i a x)=1 := by
    have h := (Finset.mem_filter.mp hx).2
    cases ha : r i false x <;> cases hb : r i true x <;> simp [ha,hb] at h ⊢
    all_goals simp [spokeBit,ha,hb,Fintype.univ_bool]
  have htwo (x y : V) (hx : x∈R) (hy : y∈R) :
      (∑ a : Bool,∑ e : Bool,spokeBit r i a x*spokeBit r i e y)=1 := by
    simp_rw [←Finset.mul_sum,←Finset.sum_mul,hone x hx,hone y hy,mul_one]
  let g (xy : V×V) := (∑ a : Bool,∑ e : Bool,spokeBit r i a xy.1*spokeBit r i e xy.2)*
    droppedRootWitnesses r i xy.1 xy.2
  calc
    _ = ∑ xy∈R×ˢR,g xy := by
      apply Finset.sum_congr rfl
      intro xy hxy
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hxy
      unfold g
      rw [htwo _ _ h₁ h₂,one_mul]
    _ ≤ ∑ xy : V×V,g xy := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun xy _ _=>mul_nonneg (by unfold spokeBit; positivity) (droppedRootWitnesses_nonneg _ _ _ _))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      rfl

end JSP960.BookPrivateCavity.SameM
