module

public import CriticalQueryActiveCenterCharge
public import CriticalQueryPhysicalTripleHist
public import Mathlib.Data.Finset.Prod
@[expose] public section

/-!
# Injections behind the active-neighbor collision bound
Use the first coordinate for the physical pop parent, the second for its
live partner, and the third for the old blocker or the other live
partner. The last two cases are disjoint. The same witness cannot be
charged at two different genuine pop parents.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [DecidableEq V]

def centerNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (L : Finset V) :
    Finset V := hostHits G w L

def physicalActiveCharges (G : SimpleGraph V) [DecidableRel G.Adj]
    (w x : V) (L D : Finset V) : Finset (V×V×V) :=
  let U := centerNeighbors G w L
  let H := centerNeighbors G w D
  ({x}:Finset V) ×ˢ ((U×ˢH) ∪ U.offDiag)

theorem physicalActiveCharges_payment (G : SimpleGraph V) [DecidableRel G.Adj]
    (w x : V) (L D : Finset V) (hLD : Disjoint L D) :
    hitsNat G L w * hitsNat G D w + (hitsNat G L w).choose 2 ≤
      (physicalActiveCharges G w x L D).card := by
  let U := centerNeighbors G w L
  let H := centerNeighbors G w D
  have hUH : Disjoint U H :=
    disjoint_of_subset_right (filter_subset _ _) (disjoint_of_subset_left (filter_subset _ _) hLD)
  have hd : Disjoint (U×ˢH) U.offDiag := by
    apply disjoint_left.mpr
    intro yz hy hz
    exact disjoint_left.mp hUH (mem_offDiag.mp hz).2.1 (mem_product.mp hy).2
  have he : (physicalActiveCharges G w x L D).card =
      U.card*H.card + U.card*(U.card-1) := by
    change ((({x}:Finset V) ×ˢ ((U×ˢH)∪U.offDiag)).card) = _
    rw [card_product,card_singleton,one_mul,card_union_of_disjoint hd,card_product,offDiag_card]
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  rw [he]
  change U.card*H.card + U.card.choose 2≤ _
  rw [Nat.choose_two_right]
  omega

theorem physicalActiveCharges_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (w x : V) (L D S : Finset V) (hx : x∈S) (hwx : G.Adj w x)
    (hLS : L⊆S) (hDS : D⊆S) (hxL : x∉L) (hxD : x∉D) (hLD : Disjoint L D) :
    physicalActiveCharges G w x L D ⊆ physicalTriple (hostHits G w S) := by
  intro v hv
  have hh := mem_product.mp hv
  have he : v.1=x := mem_singleton.mp hh.1
  have hX : v.1∈hostHits G w S := by rw [he]; exact mem_filter.mpr ⟨hx,hwx⟩
  apply mem_filter.mpr
  rcases mem_union.mp hh.2 with h|h
  · have hY := mem_filter.mp (mem_product.mp h).1
    have hZ := mem_filter.mp (mem_product.mp h).2
    refine ⟨mem_product.mpr ⟨hX,mem_product.mpr ⟨mem_filter.mpr ⟨hLS hY.1,hY.2⟩,
      mem_filter.mpr ⟨hDS hZ.1,hZ.2⟩⟩⟩,?_⟩
    refine ⟨?_,?_,fun hEq=>disjoint_left.mp hLD hY.1 (hEq.symm ▸ hZ.1)⟩
    · rw [he]; exact fun hEq=>hxL (hEq ▸ hY.1)
    · rw [he]; exact fun hEq=>hxD (hEq ▸ hZ.1)
  · have hY := mem_filter.mp (mem_offDiag.mp h).1
    have hZ := mem_filter.mp (mem_offDiag.mp h).2.1
    refine ⟨mem_product.mpr ⟨hX,mem_product.mpr ⟨mem_filter.mpr ⟨hLS hY.1,hY.2⟩,
      mem_filter.mpr ⟨hLS hZ.1,hZ.2⟩⟩⟩,?_,?_,(mem_offDiag.mp h).2.2⟩
    · rw [he]; exact fun hEq=>hxL (hEq ▸ hY.1)
    · rw [he]; exact fun hEq=>hxL (hEq ▸ hZ.1)

theorem physicalActiveCharges_live (G : SimpleGraph V) [DecidableRel G.Adj]
    (w x : V) (L D : Finset V) (v : V×V×V)
    (hv : v∈physicalActiveCharges G w x L D) : v.1=x ∧ v.2.1∈L := by
  obtain ⟨hx,hp⟩ := mem_product.mp hv
  refine ⟨mem_singleton.mp hx,?_⟩
  rcases mem_union.mp hp with h|h
  · exact (mem_filter.mp (mem_product.mp h).1).1
  · exact (mem_filter.mp (mem_offDiag.mp h).1).1

theorem physicalActiveCharges_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    (w x y : V) (L D U H : Finset V) (hne : x≠y) :
    Disjoint (physicalActiveCharges G w x L D) (physicalActiveCharges G w y U H) := by
  apply disjoint_left.mpr
  intro v hv hz
  exact hne (((physicalActiveCharges_live G w x L D v hv).1).symm.trans
    (physicalActiveCharges_live G w y U H v hz).1)

#print axioms physicalActiveCharges_payment
#print axioms physicalActiveCharges_subset
end JSP960.CriticalQuery.FixedSample
