module

public import Response.Zigzag.Palm
public import Mathlib.Data.Fintype.Powerset
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {I Ω : Type} [Fintype I] [Fintype Ω]

def term (w : Finset I → ℝ) (A T : Finset I) := if T ⊆ A then w T else 0
def partition (w : Finset I → ℝ) (A : Finset I) := ∑ T, term w A T
def value (w : Finset I → ℝ) (A : Finset I) := log (partition w A)

structure Packing (P : Palm I Ω) (w : Finset I → ℝ) : Prop where
  nn : ∀ A, 0 ≤ w A
  pos : 0 < w ∅
  incompatible : ∀ i j, j ≠ i → P.adj i j → ∀ A, i ∈ A → j ∈ A → w A = 0

variable {P : Palm I Ω} {w : Finset I → ℝ}
theorem Packing.positive (h : Packing P w) (A : Finset I) : 0 < partition w A := by
  have hh : 0 < term w A ∅ := by simpa [term] using h.pos
  exact hh.trans_le (single_le_sum (f := term w A) (by
    intro T _
    unfold term
    split
    · exact h.nn _
    exact le_rfl) (mem_univ _))

theorem Packing.increasing (h : Packing P w) {A B : Finset I} (he : A ⊆ B) :
    value w A ≤ value w B := by
  apply log_le_log (h.positive A)
  apply sum_le_sum
  intro T _
  unfold term
  split_ifs with ha hb hb
  · exact le_rfl
  · exact (hb (ha.trans he)).elim
  · exact h.nn _
  exact le_rfl

theorem Packing.disjoint_sum (h : Packing P w) {i j : I} (hne : j ≠ i)
    (ha : P.adj i j) {A : Finset I} (_hi : i ∉ A) (_hj : j ∉ A) :
    partition w (insert i (insert j A)) + partition w A =
    partition w (insert i A) + partition w (insert j A) := by
  unfold partition
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  unfold term
  by_cases hh : i ∈ T ∧ j ∈ T
  · simp [h.incompatible i j hne ha T hh.1 hh.2]
  simp only [subset_iff,mem_insert]
  split_ifs <;> grind
end Response.Zigzag
