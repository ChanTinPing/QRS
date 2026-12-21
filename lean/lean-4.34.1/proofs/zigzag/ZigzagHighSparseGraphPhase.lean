module

public import ZigzagSparseGraphPair
public import ZigzagHighSparsePhase
@[expose] public section

/-! The actual high sparse graph-moment bound, with the auxiliary
occupancy and match cutoffs chosen by the phase. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

theorem highSparseGraphPair_phase {x k b L : ℕ → ℕ} {δ ε : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (phase : 1/3 < δ) (δhigh : δ < 1) (ep : 0 < ε)
    (Lroom : ∀ᶠ i in atTop, 4*b i*L i ≤ x i) :
    ∀ᶠ i in atTop, ∀ (rows cols : Finset (Block (x i))) (f : ℕ),
      (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) →
      (rows : Set (Block (x i))).PairwiseDisjoint id → (cols : Set (Block (x i))).PairwiseDisjoint id →
      (topBlocks rows (b i)).card = k i → (topBlocks cols (b i)).card = k i →
      (internal rows).card = f → (internal cols).card = f →
      ∀ (Ω : Finset (Equiv.Perm (univ : Finset (Fin (x i))))),
      (∀ σ ∈ Ω, 4*b i*(b i*(topMatches univ (topBlocks rows (b i)) (topBlocks cols (b i)) σ).card) ≤ x i) →
      (∀ σ ∈ Ω, cellOccupancy ((remainingCells univ rows cols (b i) σ).filter
        (fun c => 4*b i < 5*(cellVertices c).card)) ≤ L i) →
      let T := 2*(f:ℝ)/(ER.pairs (x i)).card
      (∑ σ ∈ Ω, highPairGraphAverage (k:=k i) (b:=b i) rows (Slots.rename σ.symm cols) T /
        (highGraphSingleBenchmark (x i) (k i) (b i) f)^2)/((x i).factorial:ℝ) ≤ 1+ε := by
  obtain ⟨ζ,J,K,zp,ζlo,ζhi,zhalf,hJ,hK,jr⟩ := highSparseCutoffs h hk phase δhigh
  exact highSparseGraphPair_window h hk hJ hK phase δhigh zp ζlo ζhi zhalf ep jr Lroom

end Response.Zigzag.Replica.FibreRepair
