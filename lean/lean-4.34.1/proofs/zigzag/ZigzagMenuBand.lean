module

public import ZigzagMenuRead
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

def band (n a b r : ℕ) (D ε z : ℝ) :=
  (misses n a b r D (ε*scale n a b)).filter fun G =>
    z+3*(ε/16) ≤ CountGate.Y b G ∧ CountGate.Y b G ≤ z+5*(ε/16)

end Response.Zigzag.Replica.MenuAnchor
