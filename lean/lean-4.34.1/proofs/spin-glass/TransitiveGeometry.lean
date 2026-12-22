module

public import TransitiveAction
public import HEAGaussian
public import Mathlib.Data.Nat.Bitwise
@[expose] public section

/-!
# Rotations and binary-tree automorphisms

The cycle action is addition modulo L. On the leaves we use simultaneous
bit flips, which preserve agreement of every pair of high-bit prefixes.
-/

namespace Transitive
open SpinChain
noncomputable section

variable {L n : ℕ}

def rotate (a : Fin L) : Equiv.Perm (Fin L) :=
  letI : NeZero L := ⟨by have := a.isLt; omega⟩
  Equiv.addRight a

theorem rotate_to (i j : Fin L) : rotate (j-i) i = j := by
  let : NeZero L := ⟨by have := i.isLt; omega⟩
  change i + (j-i) = j
  rw [add_comm, sub_add_cancel]

private theorem residue (a i : Fin L) :
    (rotate a i).val = i.val+a.val ∨ (rotate a i).val + L = i.val+a.val := by
  change (i + a).val = _ ∨ (i + a).val + L = _
  rw [Fin.val_add]
  by_cases h : i.val+a.val < L
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (le_of_not_gt h), Nat.mod_eq_of_lt (by omega)]
    omega

theorem cycle_dist (a : Fin L) (e : Edge L) (h : e.1 < e.2) :
    dist true (move (rotate a) e) = dist true e := by
  have hi := residue a e.1
  have hj := residue a e.2
  rcases le_total (rotate a e.1) (rotate a e.2) with ht|ht
  · simp only [SpinChain.dist, move, h, ite_true, min_eq_left ht, max_eq_right ht]
    omega
  · simp only [SpinChain.dist, move, h, ite_true, min_eq_right ht, max_eq_left ht]
    omega

theorem cycle_amp (β σ : ℝ) (a : Fin L) (e : Edge L) :
    amplitude true β σ (move (rotate a) e) = amplitude true β σ e := by
  simp only [amplitude, upper]
  split
  · rename_i h; rw [cycle_dist a e h]
  · rfl

theorem cycle_symmetry (β σ : ℝ) (a : Fin L) (f : Pair L → ℝ) :
    expect true β σ (fun _ => 1) f =
    expect true β σ (fun _ => 1) (fun z => f (replicas (rotate a) z)) :=
  symmetry (cycle_amp β σ a) f

def bitFlip (a : Fin (HEA.size n)) : Equiv.Perm (Fin (HEA.size n)) where
  toFun i := ⟨i.val ^^^ a.val, Nat.xor_lt_two_pow i.isLt a.isLt⟩
  invFun i := ⟨i.val ^^^ a.val, Nat.xor_lt_two_pow i.isLt a.isLt⟩
  left_inv i := Fin.ext (by simp [Nat.xor_assoc])
  right_inv i := Fin.ext (by simp [Nat.xor_assoc])

theorem bitFlip_to (i j : Fin (HEA.size n)) : bitFlip (bitFlip j i) i = j := by
  apply Fin.ext
  change i.val ^^^ (i.val ^^^ j.val) = j.val
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem div_flip (x a k : ℕ) :
    (x ^^^ a) / HEA.size k = (x / HEA.size k) ^^^ (a / HEA.size k) := by
  simp only [HEA.size, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight, Nat.testBit_xor]

theorem dyadic_block (a i j : Fin (HEA.size n)) (k : ℕ) :
    (bitFlip a i).val / HEA.size k = (bitFlip a j).val / HEA.size k ↔
    i.val / HEA.size k = j.val / HEA.size k := by
  change (i.val ^^^ a.val) / _ = (j.val ^^^ a.val) / _ ↔ _
  rw [div_flip, div_flip]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  simpa [Nat.xor_assoc] using congrArg (fun x => x ^^^ (a.val / HEA.size k)) h

theorem level (β σ : ℝ) (a : Fin (HEA.size n)) (e : Edge (HEA.size n)) (k : Fin n) :
    HEA.layer β σ (move (bitFlip a) e) k = HEA.layer β σ e k := by
  simp only [HEA.layer, upper]
  by_cases h : e.1 < e.2
  · rcases le_total (bitFlip a e.1) (bitFlip a e.2) with ht|ht
    · simp only [move, h, ite_true, true_and, min_eq_left ht, max_eq_right ht, dyadic_block]
    · simp only [move, h, ite_true, true_and, min_eq_right ht, max_eq_left ht, dyadic_block]
      split_ifs <;> first | rfl | solve_by_elim [False.elim, Eq.symm]
  · simp [h]

theorem tree_amp (β σ : ℝ) (a : Fin (HEA.size n)) (e : Edge (HEA.size n)) :
    HEA.amp β σ (move (bitFlip a) e) = HEA.amp β σ e := by
  simp only [HEA.amp, level]

/-- The original hierarchy with fresh noise for each edge occurrence. -/
theorem tree_symmetry (β σ : ℝ) (a : Fin (HEA.size n)) (f : Pair (HEA.size n) → ℝ) :
    HEA.expect β σ n f =
    HEA.expect β σ n (fun z => f (replicas (bitFlip a) z)) := by
  rw [HEA.reduction, HEA.reduction]
  exact symmetry (tree_amp β σ a) f

end
end Transitive
