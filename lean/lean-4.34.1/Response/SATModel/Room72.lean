module

public import Response.SATModel.Samples
public import Response.SATModel.Shifted
@[expose] public section

/-!
# The 72 inward walls at the real compressed output
-/

namespace Response.SATModel.Field.Mesh
open Pack SATSign

def part (k : ℕ) := k%32 + k/32

def splitPower (u k : ℕ) := u^(k%32)*(u^32 / Q^31)^(k/32)

def rawRead (k : ℕ) :=
  Batch.sumNat Prod.snd (fun i => Batch.sumNat Prod.snd (fun j =>
     splitPower (readNat Q 100 100 (i,j)) k) small) small

def span (k : ℕ) := Q ^ part k * sampleMass

def gap (s : ℕ × SATSign.Box) :=
  min (orbitScale * rawRead s.1 - (span s.1:ℤ)*s.2.lo)
    ((span s.1:ℤ)*s.2.hi - orbitScale * rawRead s.1)

def safeRoom (s : ℕ × SATSign.Box) : Bool :=
  decide (0 < s.1 ∧ s.1 < 2048 ∧ 0 ≤ gap s ∧
    (33*orbitScale*span s.1)^2*(s.1:ℤ) ≤ (10^9*gap s)^2)

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def worth : ℕ → Bool
  | 0 => true
  | n+1 => worth n && safeRoom (orbitLimits.getD n (0,⟨0,0⟩))

theorem deserving (k : ℕ) (n : ℕ) (hk : worth k = true)
    (hn : ∀ j : Fin n, safeRoom (orbitLimits.getD (k+j.val) (0,⟨0,0⟩)) = true) :
    worth (k+n) = true := by
  induction n with
  | zero => exact hk
  | succ n ih =>
    rw [Nat.add_succ,worth,Bool.and_eq_true]
    exact ⟨ih (fun j => hn (Fin.castSucc j)),hn ⟨n,Nat.lt_succ_self n⟩⟩

theorem segment0 : ∀ j : Fin 9,
    safeRoom (orbitLimits.getD (0+j.val) (0,⟨0,0⟩)) = true := by decide +kernel

theorem segment1 : ∀ j : Fin 9,
    safeRoom (orbitLimits.getD (9+j.val) (0,⟨0,0⟩)) = true := by decide +kernel

theorem segment2 : ∀ j : Fin 9,
    safeRoom (orbitLimits.getD (18+j.val) (0,⟨0,0⟩)) = true := by decide +kernel

theorem segment3 : ∀ j : Fin 9,
    safeRoom (orbitLimits.getD (27+j.val) (0,⟨0,0⟩)) = true := by decide +kernel

theorem segment4 : ∀ j : Fin 9,
    safeRoom (orbitLimits.getD (36+j.val) (0,⟨0,0⟩)) = true := by decide +kernel

theorem segment5 : ∀ j : Fin 9,
    safeRoom (orbitLimits.getD (45+j.val) (0,⟨0,0⟩)) = true := by decide +kernel

theorem segment6 : ∀ j : Fin 9,
    safeRoom (orbitLimits.getD (54+j.val) (0,⟨0,0⟩)) = true := by decide +kernel

theorem segment7 : ∀ j : Fin 9,
    safeRoom (orbitLimits.getD (63+j.val) (0,⟨0,0⟩)) = true := by decide +kernel

theorem tested : worth 72 = true := by
  have h0 : worth 0 = true := rfl
  have h1 := deserving 0 9 h0 segment0
  have h2 := deserving 9 9 h1 segment1
  have h3 := deserving 18 9 h2 segment2
  have h4 := deserving 27 9 h3 segment3
  have h5 := deserving 36 9 h4 segment4
  have h6 := deserving 45 9 h5 segment5
  have h7 := deserving 54 9 h6 segment6
  have h8 := deserving 63 9 h7 segment7
  exact h8

#print axioms tested
end Response.SATModel.Field.Mesh
