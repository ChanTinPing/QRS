module

public import Response.Regular.DotOutsideRealEndpoint
public import Response.Regular.DotOutsideSocketFibre
public import Response.ER.Simple
@[expose] public section

/-! The all-edge endpoint is the actual complete pairing generated from a
uniform permutation of physical sockets. -/

open Finset Equiv Real Response.ER
noncomputable section
namespace Response.Regular.DotOuter

def pairIndex (i : ℕ) : ℕ := if i % 2 = 0 then i+1 else i-1

def adjacentPair {N : ℕ} (evenN : Even N) (i : Fin N) : Fin N :=
  ⟨pairIndex i.val,by
    have hi := i.isLt
    obtain ⟨z,hz⟩ := evenN
    unfold pairIndex
    split_ifs <;> omega⟩

theorem adjacentPair_involutive {N : ℕ} (evenN : Even N) :
    Function.Involutive (adjacentPair evenN) := by
  intro i
  apply Fin.ext
  change pairIndex (pairIndex i.val) = i.val
  unfold pairIndex
  split_ifs <;> omega

theorem adjacentPair_fixedFree {N : ℕ} (evenN : Even N) (i : Fin N) :
    adjacentPair evenN i ≠ i := by
  intro eq
  have h := congrArg Fin.val eq
  change pairIndex i.val = i.val at h
  unfold pairIndex at h
  split_ifs at h <;> omega

theorem adjacentPair_even {N : ℕ} (evenN : Even N) {j : ℕ} (fit : 2*j+1 < N) :
    adjacentPair evenN ⟨2*j,by omega⟩ = ⟨2*j+1,fit⟩ := by
  apply Fin.ext
  change pairIndex (2*j) = 2*j+1
  unfold pairIndex
  split_ifs <;> omega

theorem adjacentPair_odd {N : ℕ} (evenN : Even N) {j : ℕ} (fit : 2*j+1 < N) :
    adjacentPair evenN ⟨2*j+1,fit⟩ = ⟨2*j,by omega⟩ := by
  apply Fin.ext
  change pairIndex (2*j+1) = 2*j
  unfold pairIndex
  split_ifs <;> omega

def fullPairConstraints {N k : ℕ} (evenN : Even N) (σ : SocketPerm N)
    (c : Fin N → Fin k) :=
  ∀ i : Fin N, c (σ i) ≠ c (σ (adjacentPair evenN i))

theorem fullPairConstraints_iff {N k : ℕ} (evenN : Even N) (σ : SocketPerm N)
    (c : Fin N → Fin k) :
    fullPairConstraints evenN σ c ↔
      ∀ j : ℕ, (fit : 2*j+1<N) → c (σ ⟨2*j,by omega⟩) ≠ c (σ ⟨2*j+1,fit⟩) := by
  constructor
  · intro h j fit
    have eq := h ⟨2*j,by omega⟩
    rw [adjacentPair_even evenN fit] at eq
    exact eq
  · intro h i
    have hi := i.isLt
    obtain ⟨t,ht⟩ := evenN
    let g := i.val/2
    have gg : 2*g+1 < N := by dsimp [g]; omega
    by_cases he : i.val % 2 = 0
    · have eq : i = ⟨2*g,by omega⟩ := Fin.ext (by dsimp [g]; omega)
      rw [eq,adjacentPair_even ⟨t,ht⟩ gg]
      exact h g gg
    · have eq : i = ⟨2*g+1,gg⟩ := Fin.ext (by dsimp [g]; omega)
      rw [eq,adjacentPair_odd ⟨t,ht⟩ gg]
      exact (h g gg).symm

#print axioms adjacentPair_involutive
#print axioms fullPairConstraints_iff
end Response.Regular.DotOuter
