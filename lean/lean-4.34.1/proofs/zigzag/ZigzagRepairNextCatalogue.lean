module

public import ZigzagRepairNextSlots
@[expose] public section

/-! Charge a cell against the number of row subsets and column slots.
The bound depends only on the size of the residual set y. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {I J : Type} [Fintype I] [Fintype J] {m y j : ℕ} {D : ℝ}
  {V : Block n} {row : I → Block n} {col : J → Block n}

def shortCell (m : ℕ) (c : CellWitness I J (Fin n)) := (cellVertices c).card < m

def cellCost (c : CellWitness I J (Fin n)) := (2:ℝ)^((cellVertices c).card.choose 2) - 1

omit [Fintype I] [Fintype J] in
theorem cellCost_nn (c : CellWitness I J (Fin n)) : 0 ≤ cellCost c :=
  sub_nonneg.mpr (one_le_pow₀ (by norm_num))

def shortCatalogue (V : Block n) (row : I → Block n) (J : Type) [Fintype J] (m : ℕ) :=
  (cellCatalogue (J:=J) V row).filter (shortCell m)

theorem catalogue_count (s : Fintype.card I ≤ 2*y) (t : Fintype.card J ≤ 2*y)
    (h : ∀ i, (row i).card ≤ b) :
    ((shortCatalogue V row J m).filter (fun c => (cellVertices c).card = j)).card ≤
      (2*y)^2*b^j := by
  let f (p : I × J) := ((row p.1).powersetCard j).image (fun S => (p.1,p.2,S))
  have sub : (shortCatalogue V row J m).filter (fun c => (cellVertices c).card = j) ⊆
      univ.biUnion f := by
    rintro ⟨i,l,S⟩ hs
    obtain ⟨hc,e⟩ := mem_filter.mp hs
    have hh := (cellCatalogue_mem V row _).mp (mem_filter.mp hc).1
    exact mem_biUnion.mpr ⟨(i,l),mem_univ _,mem_image.mpr
      ⟨S,mem_powersetCard.mpr ⟨hh.1.trans inter_subset_left,e⟩,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g:=fun _ => b^j) (fun p _ => ?_)).trans ?_
  · unfold f
    refine card_image_le.trans ?_
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (h _) _)
  rw [sum_const,card_univ,smul_eq_mul,Fintype.card_prod,sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul s t)

def slotAmount (y : ℕ) (col : J → Block n) (c : CellWitness I J (Fin n)) :=
  cellCost c * cellSlotNumerator col c * fixedCellPayment y 0 (fun _ => False) c

theorem catalogue_charge (s : Fintype.card I ≤ 2*y) (t : Fintype.card J ≤ 2*y)
    (h : ∀ i, (row i).card ≤ b) (k : ∀ l, (col l).card ≤ b)
    (w : SlotScale b m D) (hy : D^2 ≤ y) :
    (∑ c ∈ shortCatalogue V row J m, slotAmount y col c) ≤ 4*D^5 := by
  let C := shortCatalogue V row J m
  have map (c) (hc : c ∈ C) : (cellVertices c).card ∈ Ico 2 m :=
    mem_Ico.mpr ⟨((cellCatalogue_mem V row c).mp (mem_filter.mp hc).1).2,(mem_filter.mp hc).2⟩
  rw [← sum_fiberwise_of_maps_to (g:=fun c => (cellVertices c).card) map]
  have dp := zero_lt_one.trans_le w.one
  refine le_trans (sum_le_sum (g:=fun _ => 4*D^4) fun j hj => ?_) ?_
  · let a := (2:ℝ)^(j.choose 2) * (b:ℝ)^j * (((y:ℝ)⁻¹)*exp 2)^j
    have e (c : CellWitness I J (Fin n)) (hc : c ∈ C.filter (fun c => (cellVertices c).card = j)) :
        slotAmount y col c ≤ a := by
      unfold slotAmount cellCost cellSlotNumerator fixedCellPayment a
      simp only [(mem_filter.mp hc).2,ite_false]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine mul_le_mul (sub_le_self _ zero_le_one) ?_ (by positivity) (by positivity)
      exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (k (cellColumn c)) _)
    refine (sum_le_sum e).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine le_trans ?_ (w.cell hy (mem_Ico.mp hj).1 (mem_Ico.mp hj).2.le)
    apply mul_le_mul_of_nonneg_right _ (by unfold a; positivity)
    exact_mod_cast catalogue_count (V:=V) (j:=j) (m:=m) s t h
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  have q := (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le m 2)).trans w.tiny
  exact (mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ 4*D^4)).trans_eq (by ring)

end Witness

end Response.Zigzag.Replica.FibreRepair
