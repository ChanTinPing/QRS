module

public import CriticalQueryTrueResidualSimplePathsLateWordCount
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset
noncomputable section

def p3SparseBoundaries (V : Finset ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  (range (k+1)).biUnion (fun j=>V.powersetCard j)

theorem p3_mem_sparse_boundaries (V U : Finset ℕ) (k : ℕ) :
    U∈p3SparseBoundaries V k ↔ U⊆V ∧ U.card≤k := by
  simp only [p3SparseBoundaries,mem_biUnion,mem_range,mem_powersetCard]
  constructor
  · rintro ⟨j,hj,hu,rfl⟩
    exact ⟨hu,by omega⟩
  · rintro ⟨hu,hk⟩
    exact ⟨U.card,by omega,hu,rfl⟩

theorem p3_sparse_boundaries_cap (V : Finset ℕ) (k : ℕ) :
    (p3SparseBoundaries V k).card≤(k+1)*(V.card+1)^k := by
  unfold p3SparseBoundaries
  calc
    _≤∑ j∈range (k+1),(V.powersetCard j).card := card_biUnion_le
    _≤∑ _j∈range (k+1),(V.card+1)^k := by
      apply sum_le_sum
      intro j hj
      have hJ : j≤k := by have h0 := mem_range.mp hj; omega
      rw [card_powersetCard]
      calc
        _≤V.card^j := Nat.choose_le_pow _ _
        _≤(V.card+1)^j := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
        _≤_ := Nat.pow_le_pow_right (Nat.succ_pos _) hJ
    _=_ := by simp

end
end JSP960.TerminalDegreeAdaptive.ManySpines

