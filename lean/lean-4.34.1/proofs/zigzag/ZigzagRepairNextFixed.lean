module

public import ZigzagRepairNextCatalogue
@[expose] public section

/-! Uniform estimate for small cells after fixing arbitrary points.
For very few free slots, use only the maximum number of partners per point. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {I J : Type} [Fintype I] [Fintype J] {m y : ℕ} {D : ℝ}
  {V S : Block n} {row : I → Block n} {col : J → Block n}

omit [Fintype I] [Fintype J] in
theorem area_bound (s : SlotScale b m D) (small : (y:ℝ) ≤ D^2)
    (A : Finset (CellWitness I J (Fin n))) (size : ∀ c ∈ A, (cellVertices c).card ≤ m)
    (tot : cellOccupancy A ≤ y) : (2:ℝ)^cellPairCount A ≤ exp (4*D^5) := by
  have dp := zero_lt_one.trans_le s.one
  have occ := Nat.cast_le (α:=ℝ) |>.mpr ((cellPairCount_le_width A m size).trans
    (Nat.mul_le_mul_left m tot))
  rw [Nat.cast_mul] at occ
  have width : (cellPairCount A:ℝ) ≤ D^3 :=
    occ.trans ((mul_le_mul s.tiny small (by positivity) dp.le).trans_eq (by ring))
  rw [← exp_log (by positivity : (0:ℝ) < 2^cellPairCount A),log_pow]
  apply exp_le_exp.mpr
  have log2 : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hd := pow_le_pow_right₀ s.one (by decide : 3 ≤ 5)
  linarith only [mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) (cellPairCount A)),
    width,hd,show 0 ≤ D^5 by positivity]

theorem short_average (sv : S ⊆ V) (τ : Equiv.Perm V) (w : SlotScale b m D)
    (rd : Pairwise fun i j => Disjoint (row i) (row j)) (cd : Pairwise fun i j => Disjoint (col i) (col j))
    (rc : ∀ i, (row i).card ≤ b) (cc : ∀ j, (col j).card ≤ b)
    (ri : Fintype.card I ≤ V.card-S.card+1) (cj : Fintype.card J ≤ V.card-S.card+1)
    (Ω : Finset (Equiv.Perm V)) (fix : ∀ σ ∈ Ω, fixedSlots V S τ σ)
    (sep : ∀ σ ∈ Ω, ∀ c ∈ activeCells V row col σ, Disjoint S (cellVertices c)) :
    (∑ σ ∈ Ω, (2:ℝ)^cellPairCount ((activeCells V row col σ).filter (shortCell m))) ≤
      exp (4*D^5) * (V.card-S.card).factorial := by
  let y := V.card-S.card
  let A (σ : Equiv.Perm V) := (activeCells V row col σ).filter (shortCell m)
  by_cases big : D^2 ≤ y
  · have dp := zero_lt_one.trans_le w.one
    have yp : 0 < y := by exact_mod_cast ((by positivity : 0 < D^2).trans_le big)
    have more : S.card < V.card := Nat.lt_of_sub_pos yp
    have h := fixedCellAverage_split V S τ row col sv more rd cd (shortCell m) (fun _ => False)
      cellCost cellCost_nn Ω (shortCatalogue V row J m)
      (fun _ _ c hc => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hc).1).1,(mem_filter.mp hc).2⟩)
      fix (fun σ hs c hc => sep σ hs c (mem_filter.mp hc).1)
      (L:=0) (by omega) (by intro σ _; simp [cellOccupancy])
    have cost := catalogue_charge (V:=V) (row:=row) (col:=col)
      (by dsimp only [y] at yp ⊢; omega : Fintype.card I ≤ 2*y)
      (by dsimp only [y] at yp ⊢; omega : Fintype.card J ≤ 2*y) rc cc w big
    have ex := h.trans (exp_le_exp.mpr cost)
    unfold fixedCellAverage at ex
    simp only [one_mul,cellCost,add_sub_cancel,prod_pow_eq_pow_sum] at ex
    exact (div_le_iff₀ (by positivity)).mp ex
  have card : Ω.card ≤ y.factorial :=
    (card_le_card (show Ω ⊆ univ.filter (fixedSlots V S τ) from
      fun σ hs => mem_filter.mpr ⟨mem_univ _,fix σ hs⟩)).trans (fixedSlots_card_le V S τ sv)
  have point (σ : Equiv.Perm V) (hs : σ ∈ Ω) :
      (2:ℝ)^cellPairCount (A σ) ≤ exp (4*D^5) := by
    have dis : (A σ : Set (CellWitness I J (Fin n))).PairwiseDisjoint cellVertices :=
      fun _ hi _ hj ne => activeCells_pairwiseDisjoint V row col rd cd σ
        (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne
    have sub : (A σ).biUnion cellVertices ⊆ V \ S := by
      intro x hx
      obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hx
      have hc' := (mem_filter.mp hc).1
      have hV := (cellCatalogue_mem V row c).mp (mem_filter.mp hc').1
      exact mem_sdiff.mpr ⟨(mem_inter.mp (hV.1 hx)).2,disjoint_right.mp (sep σ hs c hc') hx⟩
    refine area_bound w (not_le.mp big).le _ (fun _ hc => Nat.le_of_lt (mem_filter.mp hc).2) ?_
    rw [← cellOccupancy_union dis]
    exact (card_le_card sub).trans_eq (card_sdiff_of_subset sv)
  refine (sum_le_sum point).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card) (exp_pos _).le

#print axioms short_average
end Witness

end Response.Zigzag.Replica.FibreRepair
