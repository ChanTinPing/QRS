module

public import CriticalQueryOrderedLiftSignedDrive
@[expose] public section

/-! A true ordered pop exposes precisely the original fresh child set
and its original count. The positive-count support is proved from the
retained slice itself, not supplied as an additional assumption. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

theorem positive_mapLaw_has_source (P : FiniteLaw A) (f : A→B) (b : B)
    (h : 0<(mapLaw P f).mass b) : ∃ a,f a=b ∧ 0<P.mass a := by
  classical
  by_contra hh
  change 0<(∑ a,if f a=b then P.mass a else 0) at h
  have hz (a : A) : (if f a=b then P.mass a else 0)=0 := by
    by_cases hx : f a=b
    · rw [ite_eq_left hx]
      exact le_antisymm (le_of_not_gt (fun hp=>hh ⟨a,hx,hp⟩)) (P.nonneg a)
    · rw [ite_eq_right hx]
  simp only [hz,sum_const_zero,lt_self_iff_false] at h

end
end JSP960.CriticalQuery.Predictable

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ordered_actual_count_has_physical_support
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (x : V) (U : Finset V)
    (k : ℕ) (hk : k≤U.card) (hW : (hostHits G x U).card≤W+2)
    (a : IntegerAction W) (ha : 0<(orderedActualCount G W (.pop x U k hk)).mass a) :
    countFits (hostHits G x U) U k a := by
  classical
  let B := hostHits G x U
  have hLaw : orderedActualCount G W (.pop x U k hk)=
      mapLaw (retainedSliceLaw U k hk) (fun S=>some (offspringCountWindow W (S∩B))) := by
    unfold orderedActualCount arrivalLaw trueReadSubset
    rw [map_comp_law,map_comp_law]
    rfl
  rw [hLaw] at ha
  obtain ⟨S,hS,hp⟩:=positive_mapLaw_has_source _ _ _ ha
  have hS' : S∈U.powersetCard k := by
    by_contra hn
    change 0<(if S∈U.powersetCard k then 1/((U.powersetCard k).card:ℝ) else 0) at hp
    simp [hn] at hp
  let m := offspringCountWindow W (S∩B)
  have hCard : m.val=(S∩B).card := by
    apply Nat.min_eq_right
    exact (card_le_card inter_subset_right).trans hW
  refine ⟨m,hS.symm,?_,?_,?_⟩
  · rw [hCard]
    exact card_le_card inter_subset_right
  · rw [hCard,←(mem_powersetCard.mp hS').2]
    exact card_le_card inter_subset_left
  · rw [hCard,←(mem_powersetCard.mp hS').2,←card_sdiff_add_card_inter S B,Nat.add_sub_cancel]
    exact card_le_card (sdiff_subset_sdiff (mem_powersetCard.mp hS').1 Subset.rfl)

theorem ordered_actual_pop_erase_exact
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (x : V) (U : Finset V)
    (k : ℕ) (hk : k≤U.card) (hCap : (hostHits G x U).card≤W+2) :
    mapLaw (orderedActualStep G W (.pop x U k hk)) (fun z=>(z.1,eraseOrderArrival z.2)) =
      integerTaggedArrivalLaw G W (.pop x U k hk) := by
  classical
  apply finite_law_eq_of_path_means
  intro f
  rw [pathMean_mapLaw]
  let Q := orderedActualCount G W (.pop x U k hk)
  change pathMean (orderedPrescribedStep G W (.pop x U k hk) Q)
    (fun z=>f (z.1,eraseOrderArrival z.2))=_
  rw [ordered_prescribed_pop_has_erased_mark_free_expectation G W x U k hk Q f hCap
    (ordered_actual_count_has_physical_support G W x U k hk hCap)]
  have hMarg : mapLaw (integerTaggedArrivalLaw G W (.pop x U k hk)) Prod.fst=Q := by
    rw [integerTaggedArrivalLaw,map_comp_law]
    rfl
  rw [←hMarg,outputLift,join_fiberUpdate]

#print axioms ordered_actual_count_has_physical_support
#print axioms ordered_actual_pop_erase_exact
end
end JSP960.CriticalQuery.FixedSample

