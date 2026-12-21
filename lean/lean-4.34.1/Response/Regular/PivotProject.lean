module

public import Response.ER.Paired
@[expose] public section

open Finset Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot
variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A]
  [Fintype B] [DecidableEq B]

omit [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [DecidableEq B] in
def liftEquiv (p : A → B) (v : I → B) :
    {w : I → A // p ∘ w = v} ≃ ((i : I) → {a // p a = v i}) where
  toFun w i := ⟨w.val i,congrFun w.property i⟩
  invFun u := ⟨fun i => (u i).val,funext fun i => (u i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem project_sum (p : A → B) (F : (I → B) → ℝ) :
    (∑ w : I → A, F (p ∘ w)) = ∑ v : I → B, (∏ i, (histogram p (v i):ℝ)) * F v := by
  let f := fun w : I → A => p ∘ w
  rw [← Equiv.sum_comp (sigmaFiberEquiv f) (fun w => F (p ∘ w)), Fintype.sum_sigma]
  refine sum_congr rfl fun v _ => ?_
  have h (x : {w // f w = v}) : p ∘ sigmaFiberEquiv f ⟨v,x⟩ = v := x.property
  simp only [h,sum_const,card_univ,nsmul_eq_mul]
  rw [Fintype.card_congr (liftEquiv p v),Fintype.card_pi,Nat.cast_prod]
  rfl

omit [DecidableEq I] in
theorem prod_entries (v : I → B) (f : B → ℝ) :
    (∏ i, f (v i)) = ∏ a, f a ^ histogram v a := by
  rw [← Equiv.prod_comp (sigmaFiberEquiv v) (fun i => f (v i)), Fintype.prod_sigma]
  refine prod_congr rfl fun b _ => ?_
  have h (x : {i // v i = b}) : v (sigmaFiberEquiv v ⟨b,x⟩) = b := x.property
  simp only [h,prod_const,card_univ,histogram]

theorem projected_ways (p : A → B) (s : B → ℕ) :
    (∑ w : I → A, if histogram (p ∘ w) = s then (1:ℝ) else 0) =
      ways I s * ∏ b, (histogram p b:ℝ) ^ s b := by
  rw [project_sum p (fun v => if histogram v = s then 1 else 0),ways,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_entries v (fun b => (histogram p b:ℝ))]
  split <;> simp_all

end Response.Regular.Pivot
