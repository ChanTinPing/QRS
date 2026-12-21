module

public import ZigzagMenuFrame
public import ZigzagPosMomPlain
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

theorem read_eq (h : 0 < expected n b) (G : Graph n) (a : ℕ) (K : ℝ) :
    read a b K G = Tilt.F a K G + bump n a b + tilt n a b * CountGate.Y b G := by
  rw [read,Menu.score,CountGate.Y,← miss_sum,tilt,bump,mul_assoc,
    mul_div_cancel₀ _ (Real.sqrt_pos.2 h).ne']
  ring

theorem tilt_le (n a b : ℕ) : tilt n a b ≤ scale n a b := le_max_right _ _

#print axioms read_eq
end Response.Zigzag.Replica.MenuAnchor
