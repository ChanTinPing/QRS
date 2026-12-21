module

public import CriticalQueryProtectedChildStep
@[expose] public section

/-! True fixed-count batch hit probabilities. A common child uses the
intersection of two fresh-neighbor constraints; distinct children use
an ordered no-replacement pair in the same pool. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]
local instance (e : Prop) : Decidable e := Classical.propDecidable e

theorem probability_eq_pathMean_indicator (P : FiniteLaw X) (e : X→Prop) :
    probability P e=pathMean P (fun x=>if e x then 1 else 0) := by
  classical
  unfold probability pathMean
  simp only [mul_ite,mul_one,mul_zero]

theorem probability_push_iff [DecidableEq Y] (P : FiniteLaw X) (f : X→Y) (e : Y→Prop) :
    probability (mapLaw P f) e=probability P (fun x=>e (f x)) := by
  classical
  rw [probability_eq_pathMean_indicator (mapLaw P f) e,probability_eq_pathMean_indicator P _,
    pathMean_mapLaw]
  rfl

theorem true_ordered_rank_hit {I U : Type*}
    [Fintype I] [Fintype U] [Fintype (I↪U)] [Nonempty (I↪U)] [Nonempty U] [DecidableEq U]
    (i : I) (D : Finset U) :
    probability (uniformFinite (I↪U)) (fun g=>g i∈D)=(D.card:ℝ)/Fintype.card U := by
  rw [←probability_push_iff (uniformFinite (I↪U)) (fun g=>g i),uniform_ordered_child_one i,uniform_finite_event_card]
  simp only [filter_mem_eq_inter,univ_inter]

theorem true_same_ordered_rank_two_hits {I U : Type*}
    [Fintype I] [Fintype U] [Fintype (I↪U)] [Nonempty (I↪U)] [Nonempty U] [DecidableEq U]
    (i : I) (D E : Finset U) :
    probability (uniformFinite (I↪U)) (fun g=>g i∈D ∧ g i∈E)=((D∩E).card:ℝ)/Fintype.card U := by
  have he : (fun (g : I↪U)=>g i∈D ∧ g i∈E)=(fun g=>g i∈D∩E) := by
    funext g
    exact propext mem_inter.symm
  rw [he,true_ordered_rank_hit]

theorem true_distinct_ordered_rank_two_hits {I U : Type*}
    [Fintype I] [Fintype U] [Fintype (I↪U)] [Nonempty (I↪U)] [DecidableEq U]
    [Fintype (OrderedDistinct U)] [Nonempty (OrderedDistinct U)] [DecidableEq (OrderedDistinct U)]
    (i j : I) (h : i≠j) (D E : Finset U) :
    probability (uniformFinite (I↪U)) (fun g=>g i∈D ∧ g j∈E)≤
      (D.card:ℝ)*(E.card:ℝ)/((Fintype.card U*(Fintype.card U-1):ℕ):ℝ) := by
  let e := fun (p : OrderedDistinct U)=>p.val.1∈D ∧ p.val.2∈E
  change probability (uniformFinite (I↪U)) (fun g=>e (orderedReadPair i j h g))≤_
  rw [←probability_push_iff,uniform_ordered_child_pair _ _ h,uniform_finite_event_card,card_ordered_distinct]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hk : ((univ : Finset (OrderedDistinct U)).filter e).card≤(D.product E).card := by
    apply card_le_card_of_injOn (fun p : OrderedDistinct U=>p.val)
    · intro p hp
      exact mem_product.mpr (mem_filter.mp hp).2
    · intro a _ b _ hEq
      exact Subtype.ext hEq
  change ((univ : Finset (OrderedDistinct U)).filter e).card≤(D ×ˢ E).card at hk
  rw [card_product] at hk
  exact_mod_cast hk

#print axioms true_same_ordered_rank_two_hits
#print axioms true_distinct_ordered_rank_two_hits
end
end JSP960.CriticalQuery.Predictable
