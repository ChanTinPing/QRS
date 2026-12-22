module

public import CriticalQueryReferenceERLaw
public import Mathlib.Data.Finset.Powerset
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V]

def triangleRoster (R : Finset V) : Finset (Finset V) := R.powersetCard 3
def triangleMask (t : Finset V) : Finset (Finset V) := t.powersetCard 2

noncomputable def triangleNbrs (R t : Finset V) : Finset (Finset V) :=
  (triangleRoster R).filter (fun u => u≠t∧¬Disjoint (triangleMask t) (triangleMask u))

omit [DecidableEq V] in
theorem triangleMask_card {R t : Finset V} (ht : t∈triangleRoster R) :
    (triangleMask t).card=3 := by
  unfold triangleMask
  rw [card_powersetCard,(mem_powersetCard.mp ht).2]
  decide

theorem triangleMask_inter (s t : Finset V) :
    triangleMask s∩triangleMask t=(s∩t).powersetCard 2 := by
  ext e
  simp only [triangleMask,mem_inter,mem_powersetCard]
  constructor
  · rintro ⟨⟨hs,h⟩,ht,_⟩
    exact ⟨fun u hu => mem_inter.mpr ⟨hs hu,ht hu⟩,h⟩
  · rintro ⟨h,hC⟩
    exact ⟨⟨fun u hu => (mem_inter.mp (h hu)).1,hC⟩,
        ⟨fun u hu => (mem_inter.mp (h hu)).2,hC⟩⟩

theorem triangleMask_union_of_neighbors {R s t : Finset V} (hs : s∈triangleRoster R)
    (ht : t∈triangleNbrs R s) : (triangleMask s∪triangleMask t).card=5 := by
  have ⟨ht',hne,hMeet⟩ := mem_filter.mp ht
  obtain ⟨e,he⟩ := not_disjoint_iff_nonempty_inter.mp hMeet
  rw [triangleMask_inter] at he
  have hElem : 2≤(s∩t).card := by
    have H := card_le_card (mem_powersetCard.mp he).1
    rw [(mem_powersetCard.mp he).2] at H
    exact H
  have hInt : (s∩t).card≤2 := by
    by_contra! H
    have hs₀ := (mem_powersetCard.mp hs).2
    have ht₀ := (mem_powersetCard.mp ht').2
    have h1 : s∩t=s := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : s∩t=t := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (h2.symm.trans h1)
  have hc : (triangleMask s∩triangleMask t).card=1 := by
    rw [triangleMask_inter,card_powersetCard,show (s∩t).card=2 by omega]
    decide
  have hU := card_union_add_card_inter (triangleMask s) (triangleMask t)
  rw [triangleMask_card hs,triangleMask_card ht',hc] at hU
  omega

theorem triangleNbrs_card {R t : Finset V} (ht : t∈triangleRoster R) :
    (triangleNbrs R t).card≤3*R.card := by
  classical
  let U (e : Finset V) := R.image (fun v => insert v e)
  have hN : triangleNbrs R t⊆(triangleMask t).biUnion U := by
    intro j hj
    obtain ⟨hj',hjNe,hInt⟩ := mem_filter.mp hj
    obtain ⟨e,he⟩ := not_disjoint_iff_nonempty_inter.mp hInt
    obtain ⟨htE,hjE⟩ := mem_inter.mp he
    have hjV := (mem_powersetCard.mp hj').1
    have hjC := (mem_powersetCard.mp hj').2
    have heJ := (mem_powersetCard.mp hjE).1
    have heC := (mem_powersetCard.mp hjE).2
    have hCard : (j\e).card=1 := by rw [card_sdiff_of_subset heJ,hjC,heC]
    obtain ⟨v,hV⟩ := card_eq_one.mp hCard
    have hvj : v∈j := (mem_sdiff.mp (by rw [hV]; simp)).1
    have hJ : insert v e=j := by
      have h := sdiff_union_of_subset heJ
      have He : ({v}:Finset V) ∪ e=insert v e := by ext a; simp
      rw [hV,He] at h
      exact h
    exact mem_biUnion.mpr ⟨e,htE,mem_image.mpr ⟨v,hjV hvj,hJ⟩⟩
  calc
    _ ≤ ((triangleMask t).biUnion U).card := card_le_card hN
    _ ≤ ∑ e∈triangleMask t,(U e).card := card_biUnion_le
    _ ≤ ∑ _e∈triangleMask t,R.card := sum_le_sum fun e _ => card_image_le
    _ = _ := by simp [triangleMask_card ht]

end
end JSP960.CriticalQuery.Reference
