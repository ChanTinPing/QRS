module

public import ZigzagTransClipping
public import ZigzagRepairNextProfiles
public import ZigzagRepairNextHole
@[expose] public section

/-! The actual conditional placement probabilities for a residual
template. The normalization uses only retained permutations. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {c : ℕ} {Z : Finset (Label n (c+1))}
  {G : Graph n} {K : ℕ} {room : Block n → Prop}

def sector (Y : Finset (Label n b)) (V : Block n) := Zigzag.holes Y ∩ inside V

def sites (Z : Finset (Label n (c+1))) (V : Block n) (P : Finset (Block n)) :=
  retained Z V P (sector Z V)

def siteMass (Z : Finset (Label n (c+1))) (P : Finset (Block n)) (σ : Equiv.Perm V) :=
  weight (sector Z V) P σ / keptMass Z V P (sector Z V)

def Discrepancy (Y : Finset (Label n b)) (V : Block n) (P : Finset (Block n)) :=
  ((internal P).card:ℝ)*Uniform.intensity n b - mean V P (sector Y V) ≤ (n:ℝ)^(0.21:ℝ)

def Supports (Z : Finset (Label n (c+1))) (V : Block n) (P : Finset (Block n)) :=
  (1-3*tolerance n)*totalMass V P (sector Z V) ≤ keptMass Z V P (sector Z V)

theorem Supports.positive (h : Supports Z V P) (ht : 3*tolerance n ≤ 1/2) :
    0 < keptMass Z V P (sector Z V) :=
  lt_of_lt_of_le (mul_pos (by linarith) (total_pos _ _ _)) h

theorem Supports.prob (h : Supports Z V P) (ht : 3*tolerance n ≤ 1/2) :
    ∑ σ ∈ sites Z V P, siteMass Z P σ = 1 := by
  unfold siteMass
  rw [← sum_div]
  exact div_self (h.positive ht).ne'

theorem siteMass_nn (Z : Finset (Label n (c+1))) (P : Finset (Block n)) (σ : Equiv.Perm V) :
    0 ≤ siteMass Z P σ := by
  unfold siteMass weight keptMass
  exact div_nonneg (by positivity) (sum_nonneg fun _ _ => by unfold weight; positivity)

theorem sites_good (h : σ ∈ sites Z V P) : admissible (sector Z V) (rename σ.symm P) (holeLimit n) :=
  (mem_filter.mp (mem_filter.mp h).1).2

#print axioms Supports.prob

end Response.Zigzag.Replica.FibreRepair.Transition
end
