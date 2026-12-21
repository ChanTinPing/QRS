module

public import CriticalQueryTrueResidualForestActualCanonicalDirected
public import CriticalQueryActualLateNativeReferenceClosedCore
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample Reference
open scoped Classical
noncomputable section
variable {W : Type*} [LinearOrder W]

theorem forest_two_subset_ordered_pair_bijective (U : Finset W) :
    Function.Bijective (fun e : ForestCanonicalEdge ↥U =>
      (⟨{e.val.1.val,e.val.2.val}, by
        have h : e.val.1.val≠e.val.2.val := fun hh=>e.property.ne (Subtype.ext hh)
        rw [mem_powersetCard,card_pair h]
        exact ⟨by simp [insert_subset,e.val.1.property,e.val.2.property],rfl⟩⟩ :
        ↥(U.powersetCard 2))) := by
  constructor
  · intro e i h
    have he : ({e.val.1.val,e.val.2.val}:Finset W)={i.val.1.val,i.val.2.val} :=
      congrArg Subtype.val h
    have h1 : e.val.1.val=i.val.1.val := by
      have he1 : e.val.1.val∈({i.val.1.val,i.val.2.val}:Finset W) := by rw [←he]; simp
      have hi1 : i.val.1.val∈({e.val.1.val,e.val.2.val}:Finset W) := by rw [he]; simp
      have hle1 : i.val.1.val ≤ e.val.1.val := by
        rcases mem_insert.mp he1 with h|h
        · exact le_of_eq h.symm
        · rw [mem_singleton] at h
          rw [h]
          exact i.property.le
      have hle2 : e.val.1.val ≤ i.val.1.val := by
        rcases mem_insert.mp hi1 with h|h
        · exact le_of_eq h.symm
        · rw [mem_singleton] at h
          rw [h]
          exact e.property.le
      exact le_antisymm hle2 hle1
    have h2 : e.val.2.val=i.val.2.val := by
      have he2 : e.val.2.val∈({i.val.1.val,i.val.2.val}:Finset W) := by rw [←he]; simp
      rcases mem_insert.mp he2 with h|h
      · have : e.val.1.val < e.val.2.val := e.property
        rw [h1,h] at this
        exact (lt_irrefl _ this).elim
      · exact mem_singleton.mp h
    exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  · intro y
    obtain ⟨hU,hcard⟩ := mem_powersetCard.mp y.property
    obtain ⟨a,b,hab,h⟩ := card_eq_two.mp hcard
    have ha : a∈U := hU (by rw [h]; simp)
    have hb : b∈U := hU (by rw [h]; simp)
    rcases lt_or_gt_of_ne hab with hab'|hab'
    · exact ⟨⟨(⟨a,ha⟩,⟨b,hb⟩),hab'⟩,Subtype.ext h.symm⟩
    · exact ⟨⟨(⟨b,hb⟩,⟨a,ha⟩),hab'⟩,Subtype.ext ((pair_comm _ _).trans h.symm)⟩

def forestTwoSubsetOrderedPair (U : Finset W) : ForestCanonicalEdge ↥U≃↥(U.powersetCard 2) :=
  Equiv.ofBijective _ (forest_two_subset_ordered_pair_bijective U)

@[simp] theorem forest_two_subset_ordered_pair_apply (U : Finset W) (e : ForestCanonicalEdge ↥U) :
    (forestTwoSubsetOrderedPair U e).val={e.val.1.val,e.val.2.val} := rfl

#print axioms forest_two_subset_ordered_pair_bijective
end
end JSP960.CriticalQuery.Predictable
