module

public import BookPrivateCavitySameMStaticChordFreeze
public import BookPrivateCavitySameMReservoirMaskSplit
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem exact_mask_site_weight (q : ℝ) (e : E) :
    weightedTest (maskWeight q) (fun b : E→Bool=>b e)=q := by
  classical
  let g : E→Bool→ℝ := fun x b => if x=e then if b then 1 else 0 else 1
  have hg (b : E→Bool) : (∏ x,g x (b x))=(if b e then (1:ℝ) else 0) := by
    rw [Finset.prod_eq_single e]
    · simp [g]
    · intro x _ hx
      simp [g,hx]
    · simp
  let f : E→Bool→ℝ := fun x b=>(if b then q else 1-q)*g x b
  have hf (b : E→Bool) : (∏ x,f x (b x))=maskWeight q b*(if b e then (1:ℝ) else 0) := by
    unfold f maskWeight
    rw [Finset.prod_mul_distrib,hg]
  unfold weightedTest
  calc
    _ = ∑ b : E→Bool,∏ x,f x (b x) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [hf]
      cases hb : b e <;> simp [hb]
    _ = ∏ x,∑ b : Bool,f x b := (Fintype.prod_sum f).symm
    _ = q := by
      rw [Finset.prod_eq_single e]
      · simp [f,g,Fintype.univ_bool]
      · intro x _ hx
        simp [f,g,hx,Fintype.univ_bool]
      · simp

end JSP960.BookPrivateCavity.SameM
