module

public import ZigzagTransWeight
@[expose] public section

/-! Deterministic envelopes for the weighted placement estimates.
The bounds only use the ambient size n, the cap parameter b, and
the standard transition exponents. -/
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


def pinLimit (n : ℕ) := ⌊(n:ℝ)^(0.37:ℝ)⌋₊
def holeLimit (n : ℕ) := ⌊(n:ℝ)^(0.40:ℝ)⌋₊
def maxDegree (n : ℕ) := (n:ℝ)^(0.38:ℝ)
def maxHoles (n : ℕ) := (n:ℝ)^(1.35:ℝ)
def tolerance (n : ℕ) := (n:ℝ)^(-(0.01:ℝ))

def finishBound (n b : ℕ) :=
  let p := (b:ℝ)/((n:ℝ)/2)
  let h := maxHoles n
  let d := maxDegree n
  let M := (n:ℝ)^(0.4:ℝ)/2
  2*((n:ℝ)^(0.37:ℝ))*(h*p^2 + 2*d*p + 1/M) +
    n*(h*(h*p^4 + 2*d*p^3) + h*p^2/M)

def lossBound (n b : ℕ) :=
  let s := (n:ℝ)*(b:ℝ)^2
  let L := maxHoles n*(2*s)
  let D := 2*maxDegree n*(2*s) + maxHoles n*(b:ℝ)^2
  let p := 1/((n:ℝ)/2)^2
  L*p/((n:ℝ)^(0.37:ℝ)) + L*D*p^2 + L*p^2

structure Wide (n : ℕ) : Prop where
  large : 0 < n
  lower : 2 ≤ (n:ℝ)^(0.4:ℝ)
  room : 2*((n:ℝ)^(0.37:ℝ)) ≤ (n:ℝ)/4
  space : (n:ℝ)^(0.45:ℝ)+2*((n:ℝ)^(0.4:ℝ)) ≤ (n:ℝ)/4

structure Placement (V : Block n) (P : Finset (Block n)) (H : ER.Edges n) (b k : ℕ) : Prop where
  part : P ∈ parts V b k
  wide : 3*(n:ℝ)/4 ≤ V.card
  slots : k ≤ n
  sub : H ⊆ inside V
  degree : Degree H (maxDegree n)
  count : (H.card:ℝ) ≤ maxHoles n

theorem pin_upper (n : ℕ) : ((2*pinLimit n:ℕ):ℝ) ≤ 2*((n:ℝ)^(0.37:ℝ)) := by
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)

theorem hole_lower (w : Wide n) : (n:ℝ)^(0.4:ℝ)/2 ≤ holeLimit n := by
  unfold holeLimit
  have h := Nat.lt_floor_add_one ((n:ℝ)^(0.40:ℝ))
  linarith only [w.lower,h]

theorem space_left (w : Wide n) (p : Placement V P H b k)
    {s : ℕ} (hs : s ≤ 2*pinLimit n) : (n:ℝ)/2 ≤ ((V.card-s:ℕ):ℝ) := by
  have hi := (Nat.cast_le (α := ℝ) |>.mpr hs).trans ((pin_upper n).trans w.room)
  have hx := p.wide
  have le : s ≤ V.card := by exact_mod_cast (show (s:ℝ) ≤ V.card by linarith)
  rw [Nat.cast_sub le]
  linarith

theorem finish_le (w : Wide n) (p : Placement V P H b k) {s : ℕ} (hs : s ≤ 2*pinLimit n) :
    finishError b k s H.card (V.card-s) (holeLimit n) (maxDegree n) ≤ finishBound n b := by
  have hn := w.large
  have hx := space_left w p hs
  have hh := p.count
  have hi := (Nat.cast_le (α := ℝ) |>.mpr hs).trans (pin_upper n)
  have hk : (k:ℝ) ≤ n := Nat.cast_le.mpr p.slots
  have hd : 0 ≤ maxDegree n := by unfold maxDegree; positivity
  have hH : 0 ≤ maxHoles n := by unfold maxHoles; positivity
  have hm := hole_lower w
  unfold finishError finishBound
  dsimp only
  unfold pinCharge neutralCharge
  gcongr

theorem loss_le (w : Wide n) (p : Placement V P H b k) :
    lowerLoss V.card (H.card*(2*(internal P).card)) (pinLimit n)
      (degreeBound b P H (maxDegree n)) ≤ lossBound n b := by
  have hn := w.large
  have hh := p.count
  have hd : 0 ≤ maxDegree n := by unfold maxDegree; positivity
  have hH : 0 ≤ maxHoles n := by unfold maxHoles; positivity
  have hv : (n:ℝ)/2 ≤ V.card := by linarith [p.wide]
  have hi : ((internal P).card:ℝ) ≤ n*(b:ℝ)^2 := by
    exact_mod_cast internal_bound p.part p.slots
  have hr : (n:ℝ)^(0.37:ℝ) ≤ (pinLimit n:ℝ)+1 := (Nat.lt_floor_add_one _).le
  unfold lowerLoss markLoss degreeBound markOdds lossBound
  dsimp only
  push_cast
  gcongr
#print axioms loss_le

end Response.Zigzag.Replica.FibreRepair.Transition
end
