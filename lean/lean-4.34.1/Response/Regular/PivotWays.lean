module

public import Response.ER.Empirical
@[expose] public section

open Finset Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

omit [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] in
def pieces (v w : I → A) :
    {σ : Perm I // w ∘ σ = v} ≃ ((a : A) → {i // v i = a} ≃ {i // w i = a}) where
  toFun σ a := {
    toFun i := ⟨σ.val i.val, (congrFun σ.property i.val).trans i.property⟩
    invFun i := ⟨σ.val.symm i.val, by
      exact (congrFun σ.property _).symm.trans
        ((congrArg w (σ.val.apply_symm_apply i.val)).trans i.property)⟩
    left_inv i := Subtype.ext (σ.val.symm_apply_apply _)
    right_inv i := Subtype.ext (σ.val.apply_symm_apply _) }
  invFun e := ⟨ofFiberEquiv e,funext (ofFiberEquiv_map e)⟩
  left_inv σ := by
    apply Subtype.ext
    ext i
    rfl
  right_inv e := by
    funext a
    ext i
    rcases i with ⟨i,rfl⟩
    rfl

theorem fiber_size (v w : I → A) :
    Fintype.card {σ : Perm I // w ∘ σ = v} =
      if histogram v = histogram w then ∏ a, (histogram w a).factorial else 0 := by
  split
  next h =>
    rw [Fintype.card_congr (pieces v w),Fintype.card_pi,← h]
    refine prod_congr rfl fun i _ => Fintype.card_equiv (Fintype.equivOfCardEq (congrFun h i))
  next h =>
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun σ => h (by rw [← σ.property,histogram_comp])⟩

theorem ways_exact (w : I → A) :
    ways I (histogram w) * ∏ a, ((histogram w a).factorial:ℝ) =
      (Fintype.card I).factorial := by
  have t := Fintype.card_congr (sigmaFiberEquiv (fun σ : Perm I => w ∘ σ))
  rw [Fintype.card_sigma,Fintype.card_perm] at t
  rw [← t,ways,sum_mul,Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [fiber_size]
  split <;> simp

end Response.Regular.Pivot
