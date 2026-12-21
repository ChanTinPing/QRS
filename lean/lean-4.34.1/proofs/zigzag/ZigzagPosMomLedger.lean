module

public import ZigzagTransExcess
public import ZigzagTransClipping
public import ZigzagPosMomScale
@[expose] public section

/-! Deterministic transition bounds, with separate treatment of
the common edge count in the two occupancy regimes. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
open Hazard
variable {n c b k l f : ℕ} {V W : Block n} {P Q : Finset (Block n)}
  {Z : Finset (Label n (c+1))} {Y : Finset (Label n b)} {G : Graph n}
  {E F : ER.Edges n} {t u : EdgeField n} {η M : ℝ}

def slotField (V : Block n) (f : ℕ) : EdgeField n :=
  fun e => if e ∈ inside V then 2*localT V.card f else 0

def clipLog (Y : Finset (Label n b)) (V : Block n) (P : Finset (Block n)) :=
  let E := internal P
  let t := slotField V E.card
  exponent Y E (fun e => t e+t e) - exponent Y E t + (n:ℝ)^(0.2:ℝ)

def driftCap (n : ℕ) := (n:ℝ)^(-(0.95:ℝ))
def forcedCap (n b : ℕ) := 2*((n:ℝ)*b^2)
def holeCap (n b : ℕ) := forcedCap n b + maxHoles n
def bandCap (n b : ℕ) := (b:ℝ)*(n:ℝ)^(0.445:ℝ)
def unitCap (b : ℕ) := 2/(2:ℝ)^b

def fieldCap (n b : ℕ) :=
  (n:ℝ)^2 * (driftCap n)^4 + holeCap n b * (driftCap n)^2 + (n:ℝ)^(-0.2:ℝ)

def principalCap (n b : ℕ) :=
  ((b:ℝ)^2 * driftCap n + 8*unitCap b) * (forcedCap n b * coef n b) + 8*costLimit n

def deficitCap (n b : ℕ) :=
  fieldCap n b + principalCap n b + (n:ℝ)*b*unitCap b +
    2*((n:ℝ)*n)*unitCap b^2 + 2*costLimit n

def starCap (n b : ℕ) (M : ℝ) :=
  ((2*(n:ℝ)^(0.4:ℝ)+M)*n + 2*(n:ℝ)*b + holeCap n b*4) * unitCap b +
    (2*(n:ℝ)*n)*((b:ℝ)*driftCap n*unitCap b) +
    ((b:ℝ)^2*4)*(4*unitCap b) *
      (2*(n:ℝ)*n*unitCap b+2*(expected n b + (n:ℝ)^(0.7:ℝ)))

def excessCap (n b : ℕ) (M : ℝ) :=
  fieldCap n b + 2*principalCap n b + 2*(holeCap n b*(2*risk n b)) +
    4*costLimit n + starCap n b M

def smallSlack (n b : ℕ) :=
  driftCap n * (bandCap n b + (n:ℝ)^(0.4:ℝ)) + bandCap n b * coef n b +
    deficitCap n b + deficitCap n b + excessCap n b (bandCap n b)

def bigSlack (n b : ℕ) :=
  (n:ℝ)^2 * (driftCap n)^2 + forcedCap n b * coef n b +
    deficitCap n b + deficitCap n b + excessCap n b (forcedCap n b)

def longSlack (n b : ℕ) :=
  (n:ℝ)^2 * (driftCap n)^2 + deficitCap n b + (n:ℝ)*n*unitCap b + (n:ℝ)^(0.2:ℝ)

structure Conditions (n b : ℕ) (η : ℝ) : Prop where
  large : 4 ≤ b
  fits : b ≤ n
  small : driftCap n ≤ 1
  field : 4*(4*((b:ℝ)^2/n))*8 ≤ driftCap n
  cost : costLimit n < 1
  short : smallSlack n b ≤ η
  big : bigSlack n b ≤ (n:ℝ)^(0.35:ℝ)
  long : longSlack n b ≤ (n:ℝ)^(0.21:ℝ)
  pos : 0 < η
  tail : deficitCap n b + excessCap n b (bandCap n b) - log η ≤ (n:ℝ)^(0.2:ℝ)

structure Typical (G : Graph n) (b : ℕ) : Prop where
  ok : G ∉ tiltExceptional n b
  holes : ((Zigzag.holes (seen G b)).card:ℝ) ≤ maxHoles n
  dirt : Hazard.dirt (seen G b) ≤ (n:ℝ)^(0.7:ℝ)

structure Admitted (Z : Finset (Label n (c+1))) (V : Block n)
    (P : Finset (Block n)) (k : ℕ) : Prop where
  part : P ∈ parts V (c+1) k
  count : k ≤ n
  room : 949*n ≤ 1000*V.card
  meet : (internal P ∩ Zigzag.holes Z).card ≤ holeLimit n
  paid : cost Z P ≤ costLimit n

end Response.Zigzag.Replica.FibreRepair.Transition
