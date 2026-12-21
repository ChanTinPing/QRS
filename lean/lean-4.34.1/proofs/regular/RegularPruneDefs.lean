module

public import RegularPruneProfile
public import RegularDecodeTapes
@[expose] public section

/-! All tests other than the marked cycles are applied directly to the
decoded message and its centre. -/
open Finset Filter Real Equiv Response.ER.Warning
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted
open Marked Residual Twin

variable {k d n j : ℕ} {δ ρ : ℝ}

def supportSet (k d : ℕ) (p : ℝ) (ε : ℕ → ℝ) (n : ℕ) :=
  univ.filter fun x : Fin n → Star k (d+1) => singleTilt k d p ε n (histogram x) ≠ 0

def event (τ : (n : ℕ) → socket n (d+1) → socket n (d+1))
    (P : Graph (Fin n) d → Msg (Fin n) k d → (Fin n → Option (Fin k)) → Prop)
    (ω : Sample (Star k (d+1)) n (d+1)) : Prop :=
  ∀ G : Graph (Fin n) d, G.src = Prod.fst → G.rev = mate (τ n) ω.2 →
    P G (outTape ω.1) (centreTape ω.1)

def checks (S : Settings k d j δ ρ) (G : Graph (Fin n) d)
    (m : Msg (Fin n) k d) (h : Fin n → Option (Fin k)) : Prop :=
  enough G m h (isolatedFloor k n) ∧ smallBlocks G m ((S.τ*n)^2/(2*k)) ∧
  Coloured.sparseAt G S.L (S.α*n) ∧ NoLargeChanges G m h k δ (radius S.α n)

def prune (τ : (n : ℕ) → socket n (d+1) → socket n (d+1))
    (S : Settings k d j δ ρ) (n : ℕ) (ω : Sample (Star k (d+1)) n (d+1)) :=
  event τ (checks S) ω

end Response.Regular.PairingLimit.Planted
