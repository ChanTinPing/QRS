module

public import ZigzagRepairNextCount
public import ZigzagRepairNextFixed
@[expose] public section

/-! Residual permutations whose large cells are covered by a small
exceptional vertex set. The exceptional set need not be fixed across
different completions. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {V S : Block n} {P Q T : Finset (Block n)} {g m : ℕ} {D : ℝ}

theorem Shape.sub (s : Shape P b g) (q : Q ⊆ P) : Shape Q b g :=
  ⟨fun _ hi _ hj => s.dis (q hi) (q hj), (card_le_card q).trans s.size,
    fun _ hi => s.cap _ (q hi),fun _ hi => s.gap _ (q hi)⟩

def debris (P Q : Finset (Block n)) (b m : ℕ) (D : ℝ) :=
  ∃ Z : Block n, (Z.card:ℝ) ≤ 2*D^5*b ∧
    ∀ A ∈ P, ∀ U ∈ Q, m ≤ (U ∩ A).card → U ∩ A ⊆ Z

theorem debris.small (σ : Equiv.Perm V)
    (e : debris P (rename σ.symm Q) b m D)
    (p : Shape P b g) (q : Shape Q b g) (qv : ∀ A ∈ Q, A ⊆ V) :
    (2:ℝ)^(internal P ∩ internal (rename σ.symm Q)).card ≤
      exp (2*D^5*(b:ℝ)^2) * 2^cellPairCount ((crossCells V P Q σ).filter (shortCell m)) := by
  let C := crossCells V P Q σ
  let A := C.filter (fun c => ¬shortCell m c)
  have dis := activeCells_pairwiseDisjoint V (fun i : restrictRows V P => i.val)
    (fun j : Q => j.val) (fun i j ne =>
      restrictRows_disjoint V P p.dis i.property j.property (fun h => ne (Subtype.ext h)))
      (fun i j ne => q.dis i.property j.property (fun h => ne (Subtype.ext h))) σ
  have dA : (A : Set (CellWitness (restrictRows V P) Q (Fin n))).PairwiseDisjoint cellVertices :=
    fun _ hi _ hj ne => dis (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne
  obtain ⟨Z,bound,hZ⟩ := e
  have sub : A.biUnion cellVertices ⊆ Z := by
    intro x hx
    obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hs,h⟩ := mem_filter.mp hc
    obtain ⟨B,hB,U,hU,ht⟩ := cell_in_pair _ _ _ _ hs
    exact hZ B hB U hU ((not_lt.mp h).trans (card_le_card ht)) (ht hx)
  have z := card_le_card sub
  rw [cellOccupancy_union dA] at z
  have width := cellPairCount_le_width A b (by
    intro c hc
    obtain ⟨B,hB,U,_,ht⟩ := cell_in_pair _ _ _ _ (mem_filter.mp hc).1
    exact (card_le_card (ht.trans inter_subset_right)).trans (p.cap B hB))
  have d := Nat.cast_le (α:=ℝ) |>.mpr (width.trans (Nat.mul_le_mul_left _ z))
  rw [Nat.cast_mul] at d
  have h₂ : (2:ℝ)^cellPairCount A ≤ exp (2*D^5*(b:ℝ)^2) := by
    rw [← exp_log (by positivity : (0:ℝ) < 2^cellPairCount A),log_pow]
    apply exp_le_exp.mpr
    have l : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [d,mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) b),
      mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) (cellPairCount A))]
  have e' : cellPairCount C = cellPairCount (C.filter (shortCell m)) + cellPairCount A :=
    (sum_filter_add_sum_filter_not C (shortCell m) (fun c => (cellVertices c).card.choose 2)).symm
  rw [crossResidue_cellPairCount _ _ _ qv p.dis q.dis σ]
  change (2:ℝ)^cellPairCount C ≤ _
  rw [e',pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

#print axioms debris.small
end Witness

end Response.Zigzag.Replica.FibreRepair
