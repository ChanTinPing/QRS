module

public import BookPrivateCavitySameMReservoirUniqueLeg
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
open Classical
variable {K : Type*} [Fintype K] [DecidableEq K]

noncomputable def maskSplit (P : K→Prop) [DecidablePred P] :
    (K→Bool) ≃ ({x // P x}→Bool) × ({x // ¬P x}→Bool) :=
  (Equiv.arrowCongr (Equiv.sumCompl P).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

omit [DecidableEq K] in
theorem maskSplit_weight (q : ℝ) (P : K→Prop) [DecidablePred P] (b : K→Bool) :
    maskWeight q b =
      maskWeight q (fun x : {x // P x} => b x.1)*
      maskWeight q (fun x : {x // ¬P x} => b x.1) := by
  unfold maskWeight
  rw [Fintype.prod_equiv (Equiv.sumCompl P).symm _
    (fun s => if b (Equiv.sumCompl P s)=true then q else 1-q) (by simp),
    Fintype.prod_sum_type]
  rfl

theorem maskSplit_sum (q : ℝ) (P : K→Prop) [DecidablePred P]
    (f : ({x // P x}→Bool)→({x // ¬P x}→Bool)→ℝ) :
    (∑ b : K→Bool, maskWeight q b*f (fun x => b x.1) (fun x => b x.1)) =
      ∑ x : {x // P x}→Bool,∑ y : {x // ¬P x}→Bool,
        maskWeight q x*maskWeight q y*f x y := by
  rw [Fintype.sum_equiv (maskSplit P) _
    (fun z => maskWeight q z.1*maskWeight q z.2*f z.1 z.2) (by
      intro b
      change maskWeight q b * _ = (maskWeight q (fun x : {x // P x} => b x.1) *
         maskWeight q (fun x : {x // ¬P x} => b x.1)) * _
      rw [←maskSplit_weight]
      rfl)]
  exact Fintype.sum_prod_type _

theorem maskSubset_marginal (q : ℝ) (P : K→Prop) [DecidablePred P] (f : ({x // P x}→Bool)→ℝ) :
    (∑ b : K→Bool, maskWeight q b * f (fun x => b x.1)) =
      ∑ x : {x // P x}→Bool, maskWeight q x*f x := by
  rw [maskSplit_sum q P (fun x _ => f x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [show ∀ a b c : ℝ, a*b*c=(a*c)*b from fun a b c => by ring,←Finset.mul_sum,
    maskWeight_total,mul_one]

end JSP960.BookPrivateCavity.SameM.Reservoir

