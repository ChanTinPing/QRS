module

public import Response.SATModel.Samples
public import Response.SATModel.Shifted
@[expose] public section

/-!
# Shared dyadic blocks for all powers up to 65536

The decoder uses the same base and the same denominator for the
two laws being compared. The extra work on overlaps is deliberate:
every level can be checked by one isolated kernel comparison.
-/
namespace Response.SATModel.Field.Mesh
open Pack

def large : ℕ := 2^690
def actualCode (t : ℕ) :=
  Batch.sumNat Prod.snd (fun i => Batch.sumNat Prod.snd (fun j =>
    deck Q large (Pack.step Q (readNat Q 100 100 (i,j)) t) 7) small) small

def hitNat (q i : ℕ) := q * (32^i-31^i) / 32^i
def pilotCode (t : ℕ) :=
  Batch.sumNat Prod.snd (fun i =>
    deck Q large (Pack.step Q (hitNat Q i.1) t) 7) pilot

def bmass (k : ℕ) := sampleMass * Q^digits 7 k
def baseNum (t k : ℕ) := digit large (actualCode t) k
def cellNum (t k : ℕ) := digit large (pilotCode t) k * 10^18

def tinyPair (t k : ℕ) :=
  let a := baseNum t k ^ 2
  let b := cellNum t k * bmass k
  decide (max a b * 10^14 ≤ min a b * 10^14 + 237*bmass k^2)

def passBlock (t : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => passBlock t k && tinyPair t k

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

theorem scale0 : passBlock 0 128 = true := by decide +kernel
theorem scale1 : passBlock 1 128 = true := by decide +kernel
theorem scale2 : passBlock 2 128 = true := by decide +kernel
theorem scale3 : passBlock 3 128 = true := by decide +kernel
theorem scale4 : passBlock 4 128 = true := by decide +kernel
theorem scale5 : passBlock 5 128 = true := by decide +kernel
theorem scale6 : passBlock 6 128 = true := by decide +kernel
theorem scale7 : passBlock 7 128 = true := by decide +kernel
theorem scale8 : passBlock 8 128 = true := by decide +kernel
theorem scale9 : passBlock 9 128 = true := by decide +kernel
theorem scale10 : passBlock 10 128 = true := by decide +kernel
theorem scaleAll (t : ℕ) (ht : t ≤ 10) : passBlock t 128 = true := by
  have h : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact scale0
  · exact scale1
  · exact scale2
  · exact scale3
  · exact scale4
  · exact scale5
  · exact scale6
  · exact scale7
  · exact scale8
  · exact scale9
  · exact scale10

theorem rim : baseNum 10 64 * 10^9 ≤ 108*bmass 64 ∧
    cellNum 10 64 * 10^14 ≤ 169*bmass 64 := by decide +kernel

#print axioms scaleAll
#print axioms rim
end Response.SATModel.Field.Mesh
