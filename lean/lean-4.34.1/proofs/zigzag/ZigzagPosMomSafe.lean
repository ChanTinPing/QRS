module

public import ZigzagPosMomExchange
@[expose] public section

/-! The count threshold and the colouring test share the same fresh
graph. No independence between these events is needed. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Slots Shadow
variable {n x b k f : ℕ} {V : Block n} {P : Finset (Block x)}

def Safe (Y₀ : Finset (Label n (b+1))) (x k g r : ℕ) (z κ η ε : ℝ) : Prop :=
  ∀ {T : Finset (Label n (b+1))} {V : Block n} (hv : V.card = x)
      {P : Finset (Block x)} {upper : Bool} {K : ℕ},
    T ⊆ Y₀ → V = left T ∅ → P.card + T.card ≤ K →
    Witness.Shape P b g → Witness.Profile P b upper →
    Witness.points P = x → (topBlocks P b).card = k → Enough P b k z κ →
    finiteMean (fun X : Graph n => CountGate.step (z+η) (CountGate.Y (x:=x) b (Shadow.project (V:=V) (x:=x) hv X)) *
      graphTest (n:=n) (b:=b+1) Y₀ (fun H : Graph n => K+r < chi H) X) ≤ ε

end CountGate

end Response.Zigzag.Replica.FibreRepair
