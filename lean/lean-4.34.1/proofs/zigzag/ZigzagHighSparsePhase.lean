module

public import ZigzagHighSparsePlacement
public import Response.Zigzag.Minimum
@[expose] public section

/-! Choose the auxiliary collision and occupancy cutoffs from the
actual high phase. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem highSparseCutoffs {x k b : ℕ → ℕ} {δ : ℝ} (h : Peak x b (1+δ))
    (hk : OrderAt x (fun i => (k i:ℝ)) 1) (phase : 1/3 < δ) (δhigh : δ < 1) :
    ∃ (ζ : ℝ) (J K : ℕ → ℕ), 0 < ζ ∧ 1-2*δ < ζ ∧ ζ < δ ∧ ζ < 1/2 ∧
      OrderAt x (fun i => (J i:ℝ)) (1-δ) ∧ OrderAt x (fun i => (K i:ℝ)) ζ ∧
      ∀ᶠ i in atTop, 10*topPoissonMean (x i) (k i) (b i) ≤ J i := by
  let S i := topPoissonMean (x i) (k i) (b i)
  let Y i := 10*S i+1
  let J i := ⌊Y i⌋₊
  have ζroom : max (0:ℝ) (1-2*δ) < min δ (1/2) := by
    exact lt_min (max_lt (by linarith) (by linarith)) (max_lt (by norm_num) (by linarith))
  obtain ⟨ζ,ζlo,ζhi⟩ := exists_between ζroom
  have zp : 0 < ζ := (le_max_left ..).trans_lt ζlo
  let K i := ⌊(x i:ℝ)^ζ⌋₊
  have hK : OrderAt x (fun i => (K i:ℝ)) ζ := by
    have o := (OrderAt.base h.large).power ζ
    rw [mul_one] at o
    exact o.round_down zp h.large
  have hY : OrderAt x Y (1-δ) := by
    have rate := (((OrderAt.fixed h.large (by norm_num : (0:ℝ)<10)).mul (topPoissonMean_order h hk)).add
      (OrderAt.fixed h.large zero_lt_one) h.large)
    simpa only [Y,S,zero_add,max_eq_left (show 0 ≤ 1-δ by linarith)] using rate
  have hJ : OrderAt x (fun i => (J i:ℝ)) (1-δ) := hY.round_down (by linarith) h.large
  refine ⟨ζ,J,K,zp,(le_max_right ..).trans_lt ζlo,ζhi.trans_le (min_le_left ..),
    ζhi.trans_le (min_le_right ..),hJ,hK,Eventually.of_forall fun i => ?_⟩
  have f := Nat.lt_floor_add_one (Y i)
  change Y i < (J i:ℝ)+1 at f
  unfold Y at f
  linarith only [f]

theorem highSparsePlacement_phase {x k b L : ℕ → ℕ} {δ ε : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (phase : 1/3 < δ) (δhigh : δ < 1) (ep : 0 < ε)
    (Lroom : ∀ᶠ i in atTop, 4*b i*L i ≤ x i) :
    ∀ᶠ i in atTop, ∀ (rows cols : Finset (Finset (Fin (x i)))),
      (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) →
      (rows : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (cols : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (topBlocks rows (b i)).card = k i → (topBlocks cols (b i)).card = k i →
      ∀ (Ω : Finset (Equiv.Perm (univ : Finset (Fin (x i))))),
      (∀ σ ∈ Ω, 4*b i*(b i*(topMatches univ (topBlocks rows (b i)) (topBlocks cols (b i)) σ).card) ≤ x i) →
      (∀ σ ∈ Ω, cellOccupancy ((remainingCells univ rows cols (b i) σ).filter
        (fun c => 4*b i < 5*(cellVertices c).card)) ≤ L i) →
      exp (-placementEdgeExponent univ rows cols) *
        (∑ σ ∈ Ω, highPlacementWeight univ rows cols (k i) (b i) σ)/((x i).factorial:ℝ) ≤ 1+ε := by
  obtain ⟨ζ,J,K,zp,ζlo,ζhi,zhalf,hJ,hK,jr⟩ := highSparseCutoffs h hk phase δhigh
  exact highSparsePlacement_window h hk hJ hK phase δhigh zp ζlo ζhi zhalf ep jr Lroom

end Response.Zigzag.Replica.FibreRepair
