module

public import ZigzagTransEnvelope
public import ZigzagRepairNextHole
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue Slots
variable {n b k : ℕ} {u B : ℕ → ℕ}

open Witness

def Paid (P : Finset (Block n)) (c : ℕ) (D R δ : ℝ) : Prop :=
  2*exp (2*(n:ℝ)^(0.21:ℝ))*(((P.card:ℝ)+1)*exp (slotExponent c D)*
    ((2:ℝ)^(holeLimit n)*discount (points P) c+R/expectedPartitions c P)) ≤ δ

end Response.Zigzag.Replica.FibreRepair.Transition
