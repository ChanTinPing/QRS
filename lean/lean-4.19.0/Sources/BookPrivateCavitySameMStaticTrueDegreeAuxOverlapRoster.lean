module

public import BookPrivateCavitySameMStaticTrueDegreeAuxRootedImage
public import RemovalTerminalLawEarlyTrackingBFLMomentRoster
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

def degreeAuxMatchedLabels {L H : Type*} [Fintype L] [DecidableEq L] [DecidableEq H]
    (root : L) (W : Finset H) (f : L→H) : Finset L :=
  (univ.erase root).filter fun j=>f j∈W

theorem degree_aux_overlap_roster_count {L H : Type*} [Fintype L] [Fintype H]
    [DecidableEq L] [DecidableEq H] (root : L) (val : H) (W : Finset H) (A : Finset (L→H))
    (hRoot : ∀ f∈A,f root=val) (v j : ℕ)
    (hv : Fintype.card L=v+1) (hW : W.card≤v+1) :
    (A.filter fun f=>(degreeAuxMatchedLabels root W f).card=j).card ≤
      (v+1)^(2*j)*(Fintype.card H)^(v-j) := by
  classical
  let P : Finset (Finset L) := (univ.erase root).powersetCard j
  let C (S : Finset L) := A.filter fun f=>degreeAuxMatchedLabels root W f=S
  let Aj := A.filter fun f=>(degreeAuxMatchedLabels root W f).card=j
  have hAj : Aj⊆P.biUnion C := by
    intro f hf
    obtain ⟨hA,hj⟩ := mem_filter.mp hf
    exact mem_biUnion.mpr ⟨degreeAuxMatchedLabels root W f,
      mem_powersetCard.mpr ⟨filter_subset _ _,hj⟩,mem_filter.mpr ⟨hA,rfl⟩⟩
  have hP : P.card≤(v+1)^j := by
    unfold P
    rw [card_powersetCard,card_erase_of_mem (mem_univ root),card_univ,hv]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hC (S : Finset L) (hS : S∈P) : (C S).card≤(v+1)^j*(Fintype.card H)^(v-j) := by
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hS
    have hRootS : root∉S := fun h=>(mem_erase.mp (hSub h)).1 rfl
    have hUS : ({root}∪S : Finset L).card=1+j := by
      rw [card_union_of_disjoint (disjoint_singleton_left.mpr hRootS),card_singleton,hCard]
    have hbound := labelled_overlap_card_bound ({root}:Finset L) S W (fun _=>val) (C S)
      (by intro f hf i hi; obtain rfl:= mem_singleton.mp hi; exact hRoot f (mem_filter.mp hf).1)
      (by
        intro f hf i hi
        have H := (mem_filter.mp hf).2
        change degreeAuxMatchedLabels root W f=S at H
        rw [←H] at hi
        exact (mem_filter.mp hi).2)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hv,hUS,hCard] at hbound
    have hExp : v+1-(1+j)=v-j := by omega
    rw [hExp] at hbound
    exact hbound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hW _))
  calc
    Aj.card ≤ (P.biUnion C).card := card_le_card hAj
    _ ≤ ∑ S∈P,(C S).card := card_biUnion_le
    _ ≤ ∑ _S∈P,(v+1)^j*(Fintype.card H)^(v-j) := sum_le_sum hC
    _ = P.card*((v+1)^j*(Fintype.card H)^(v-j)) := by simp
    _ ≤ (v+1)^j*((v+1)^j*(Fintype.card H)^(v-j)) := Nat.mul_le_mul_right _ hP
    _ = _ := by rw [←mul_assoc,←pow_add]; congr 2; omega
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
