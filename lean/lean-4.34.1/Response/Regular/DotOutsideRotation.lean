module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Perm
@[expose] public section

/-! Physical permutation invariance for moving a new pair past a previously
sampled block of single sockets. Side conditions keep the program within the
reservoir, rather than replacing its graph law by independent draws. -/

open Finset
namespace Response.Regular.DotOuter

def rotatePairIn (base singles i : ℕ) : ℕ :=
  if i < base then i
  else if i < base+2 then i+singles
  else if i < base+singles+2 then i-2
  else i

def rotatePairOut (base singles i : ℕ) : ℕ :=
  if i < base then i
  else if i < base+singles then i+2
  else if i < base+singles+2 then i-singles
  else i

def insertPair {N : ℕ} (base singles : ℕ) (fit : base+singles+2 ≤ N) :
    Equiv.Perm (Fin N) where
  toFun i := ⟨rotatePairIn base singles i,by
    have hi := i.isLt
    unfold rotatePairIn
    split_ifs <;> omega⟩
  invFun i := ⟨rotatePairOut base singles i,by
    have hi := i.isLt
    unfold rotatePairOut
    split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    change rotatePairOut base singles (rotatePairIn base singles i) = i.val
    unfold rotatePairIn rotatePairOut
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    change rotatePairIn base singles (rotatePairOut base singles i) = i.val
    unfold rotatePairIn rotatePairOut
    split_ifs <;> omega

theorem pairRotation_fixed {N b s : ℕ} (h : b+s+2 ≤ N) {i : Fin N}
    (hi : (i:ℕ)<b) : insertPair b s h i = i := by
  simp [insertPair,rotatePairIn,hi]

theorem pairRotation_new {N b s : ℕ} (h : b+s+2 ≤ N) {i : Fin N}
    (lo : b ≤ (i:ℕ)) (hi : (i:ℕ) < b+2) :
    ((insertPair b s h i : Fin N) : ℕ) = i+s := by
  simp [insertPair,rotatePairIn,not_lt.mpr lo,hi]

theorem pairRotation_single {N b s : ℕ} (h : b+s+2 ≤ N) {i : Fin N}
    (lo : b+2 ≤ (i:ℕ)) (hi : (i:ℕ) < b+s+2) :
    ((insertPair b s h i : Fin N) : ℕ) = i-2 := by
  have b0 : b ≤ (i:ℕ) := by omega
  simp [insertPair,rotatePairIn,not_lt.mpr lo,not_lt.mpr b0,hi]

/-- Precomposition by a prescribed physical socket permutation changes no
finite average over uniform socket permutations. -/
theorem perm_sum_comp {N : ℕ} {A : Type} [AddCommMonoid A] (π : Equiv.Perm (Fin N))
    (f : Equiv.Perm (Fin N) → A) :
    ∑ σ, f (π.trans σ) = ∑ σ, f σ := by
  let e : Equiv.Perm (Equiv.Perm (Fin N)) :=
    { toFun := fun σ => π.trans σ
      invFun := fun σ => π.symm.trans σ
      left_inv := by intro σ; ext i; simp
      right_inv := by intro σ; ext i; simp }
  exact Equiv.sum_comp e f

#print axioms insertPair
#print axioms perm_sum_comp
end Response.Regular.DotOuter
