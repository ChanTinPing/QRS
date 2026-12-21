module

public import Response.Regular.CoversCodes
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι A B Γ Δ : Type*} [Fintype ι] [DecidableEq A] [DecidableEq B]
variable {R : PinRule ι A Γ} {S : PinRule ι B Δ}
variable {V : PinView R} {W : PinView S} {F : Finset (Finset A)} {G : Finset (Finset B)}

theorem selection_sum (v : CoversCodes V F) (w : CoversCodes W G)
    (m : Γ → Δ → ℝ) :
    (∑ x ∈ R.states, ∑ y ∈ S.states, |R.coeff x*S.coeff y*m x y|) ≤
      ∑ I ∈ F, ∑ J ∈ G, (2:ℝ)^(I.card+J.card) *
        ∑ x ∈ selectionBlock V W I J, |m x.1 x.2| := by
  let P := R.states ×ˢ S.states
  let T := F ×ˢ G
  let c := fun x : Γ × Δ => (V.selected x.1,W.selected x.2)
  let f := fun x : Γ × Δ => |R.coeff x.1*S.coeff x.2*m x.1 x.2|
  have eq : (∑ x ∈ P with c x ∈ T, f x) = ∑ x ∈ P, f x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨a,b⟩ := Finset.mem_product.mp hx
    by_cases t : R.coeff x.1 = 0
    · simp [f,t]
    by_cases u : S.coeff x.2 = 0
    · simp [f,u]
    exact ite_eq_left (Finset.mem_product.mpr ⟨(v _ a t).1,(w _ b u).1⟩)
  have h := Finset.sum_fiberwise_eq_sum_filter P T c f
  rw [eq] at h
  unfold P T at h
  rw [Finset.sum_product,Finset.sum_product] at h
  rw [← show (∑ I ∈ F, ∑ J ∈ G,
      ∑ x ∈ R.states ×ˢ S.states with c x = (I,J), f x) =
      ∑ x ∈ R.states, ∑ y ∈ S.states, |R.coeff x*S.coeff y*m x y| from h]
  refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => ?_
  have t : ((R.states ×ˢ S.states).filter fun x => c x = (I,J)) = selectionBlock V W I J := by
    ext x
    simp [selectionBlock,c]
  rw [t,Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨a,i,j⟩ := Finset.mem_filter.mp hx
  obtain ⟨l,r⟩ := Finset.mem_product.mp a
  by_cases e : R.coeff x.1 = 0
  · simp only [f,e,zero_mul,abs_zero]; positivity
  by_cases u : S.coeff x.2 = 0
  · simp only [f,u,mul_zero,zero_mul,abs_zero]; positivity
  unfold f
  rw [abs_mul,abs_mul,pow_add,← i,← j]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (v _ l e).2 (w _ r u).2 (abs_nonneg _)
    (by positivity)) (abs_nonneg _)

end Response.Regular
