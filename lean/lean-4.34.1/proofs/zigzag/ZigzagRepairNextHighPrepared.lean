module

public import ZigzagProfileRows
public import ZigzagRepairNextHighClip
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n b k : ℕ} {G : Graph n} {q : ℕ × ℕ} {w : ℝ} {f : ℕ → ℕ}

def HighPrepared (G : Graph n) (b k : ℕ) (q : ℕ × ℕ) (w : ℝ) :=
  ∃ f : ℕ → ℕ, Shape b (sites n b q) (colors k q) (saddle n b k q) f ∧
    roomy b (colors k q) ∧ ∀ T ∈ batch G b 0 q,
    ∃ P ∈ parts (left T.1 T.2) b (colors k q),
      (∀ i ∈ Ico 1 b, multiplicity P i = f i) ∧
      Witness.Shape P (b-1) (slack b) ∧ Witness.Profile P (b-1) true ∧
      topPoissonMean (sites n b q) (f (b-1)) (b-1) /2 + w ≤
        log ((batch G b 0 q).card:ℝ) + log (Witness.expectedPartitions (b-1) P)

end Response.Zigzag.Replica.Profile