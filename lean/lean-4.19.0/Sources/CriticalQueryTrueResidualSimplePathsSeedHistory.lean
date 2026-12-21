module

public import CriticalQueryTrueResidualSimplePathsSeedQuad
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem residual_simple_seed_historical_labels (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z : V) (B : ℕ)
    (hBx : ∀ a,a≠x → (hostHits G a (neighbors G x)).card≤B)
    (hBz : ∀ a,a≠z → (hostHits G a (neighbors G z)).card≤B)
    (U : Finset V) :
    ((residualSimpleThreeSeedRoster G x z).filter
      (fun q=>q.1∈U ∨ q.2∈U)).card≤2*B*U.card := by
  let Q := residualSimpleThreeSeedRoster G x z
  let F := fun v=>Q.filter (fun q=>q.1=v)
  let S := fun v=>Q.filter (fun q=>q.2=v)
  have hF : (U.biUnion F).card≤U.card*B := by
    refine card_biUnion_le.trans ?_
    have h := sum_le_sum (s:=U) (fun u _=>residual_simple_seed_first_pin G x z u B hBx)
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using h
  have hS : (U.biUnion S).card≤U.card*B := by
    refine card_biUnion_le.trans ?_
    have h := sum_le_sum (s:=U) (fun u _=>residual_simple_seed_second_pin G x z u B hBz)
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using h
  have hSub : (Q.filter (fun q=>q.1∈U ∨ q.2∈U))⊆U.biUnion F∪U.biUnion S := by
    intro q h
    obtain ⟨hQ,h⟩:=mem_filter.mp h
    exact mem_union.mpr (h.imp
      (fun h=>mem_biUnion.mpr ⟨q.1,h,mem_filter.mpr ⟨hQ,rfl⟩⟩)
      (fun h=>mem_biUnion.mpr ⟨q.2,h,mem_filter.mpr ⟨hQ,rfl⟩⟩))
  change (Q.filter (fun q=>q.1∈U ∨ q.2∈U)).card≤_
  have hh := (card_le_card hSub).trans (card_union_le ..)
  rw [Nat.mul_comm (2*B) U.card,Nat.mul_comm 2 B,←Nat.mul_assoc]
  omega

end
end JSP960.CriticalQuery.FixedSample

