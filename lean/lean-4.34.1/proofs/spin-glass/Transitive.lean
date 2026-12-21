module

public import TransitivePairs
public import TransitiveGeometry
public import HEAOrder
public import Order
@[expose] public section

/-!
# All distances on the cycle and all pairs of hierarchical leaves

G is the disorder average of the square of the conditional spin
correlation in the original Hamiltonian. Both models have W = 1.
-/

namespace Transitive
open SpinChain MeasureTheory FiniteField
noncomputable section

variable {L n : ℕ}

def cycleWeight (β σ : ℝ) (g : Edge L → ℝ) :=
  Covariance.law (fun _ => 1) (energy true σ g) β

def treeWeight (β σ : ℝ) (g : HEA.Noise n → ℝ) :=
  Covariance.law (fun _ => 1) (HEA.exponent β σ g) 1

def cycleG (β σ : ℝ) (i j : Fin L) :=
  disorderSquare (cycleWeight β σ) (fun x => bond x (i,j))

def treeG (β σ : ℝ) (i j : Fin (HEA.size n)) :=
  disorderSquare (treeWeight (n := n) β σ) (fun x => bond x (i,j))

theorem cycle_pair (β σ : ℝ) (i j : Fin L) :
    cycleG β σ i j = expect true β σ (fun _ => 1) (two i j) := by
  rw [expect_energy]
  exact integral_congr_ae (ae_of_all _ fun g => two_point (cycleWeight β σ g) i j)

theorem tree_pair (β σ : ℝ) (i j : Fin (HEA.size n)) :
    treeG β σ i j = HEA.expect β σ n (two i j) :=
  integral_congr_ae (ae_of_all _ fun g => two_point (treeWeight β σ g) i j)

theorem cycle_all (β σ : ℝ) :
    Estimates (L := L) (expect true β σ (fun _ => 1)) :=
  estimates (amplitude true β σ) (fun _ => rfl)
    (fun i j => ⟨rotate (j-i), rotate_to i j, cycle_symmetry β σ _⟩)

theorem tree_all (β σ : ℝ) (n : ℕ) : Estimates (HEA.expect β σ n) :=
  estimates (HEA.amp β σ) (HEA.reduction β σ)
    (fun i j => ⟨bitFlip (bitFlip j i), bitFlip_to i j, tree_symmetry β σ _⟩)

theorem cycle_row (β σ : ℝ) (i : Fin L) :
    (∑ j, cycleG β σ i j) / (L:ℝ) =
      expect true β σ (fun _ => 1) (fun z : Pair L => overlap z ^ 2) := by
  simp only [cycle_pair]
  exact (cycle_all β σ).row i

theorem tree_row (β σ : ℝ) (i : Fin (HEA.size n)) :
    (∑ j, treeG β σ i j) / (HEA.size n : ℝ) =
      HEA.expect β σ n (fun z => overlap z ^ 2) := by
  simp only [tree_pair]
  exact (tree_all β σ n).row i

theorem cycle (β σ : ℝ) (i j : Fin L) :
    1 - cycleG β σ i j ≤
      2 * (1 - expect true β σ (fun _ => 1) (fun z : Pair L => overlap z ^ 2)) := by
  rw [cycle_pair]
  exact (cycle_all β σ).every i j

theorem tree (β σ : ℝ) (i j : Fin (HEA.size n)) :
    1 - treeG β σ i j ≤ 2 * (1 - HEA.expect β σ n (fun z => overlap z ^ 2)) := by
  rw [tree_pair]
  exact (tree_all β σ n).every i j

theorem cycle_four (β σ : ℝ) (i j k l : Fin L) :
    1 - disorderSquare (cycleWeight β σ) (fun x => bond x (i,j) * bond x (k,l)) ≤
      4 * (1 - expect true β σ (fun _ => 1) (fun z : Pair L => overlap z ^ 2)) := by
  have h : disorderSquare (cycleWeight β σ) (fun x => bond x (i,j) * bond x (k,l)) =
      expect true β σ (fun _ => 1) (four i j k l) := by
    rw [expect_energy]
    exact integral_congr_ae (ae_of_all _ fun g => four_point (cycleWeight β σ g) i j k l)
  rw [h]
  exact (cycle_all β σ).quadruple i j k l

theorem tree_four (β σ : ℝ) (i j k l : Fin (HEA.size n)) :
    1 - disorderSquare (treeWeight (n := n) β σ) (fun x => bond x (i,j) * bond x (k,l)) ≤
      4 * (1 - HEA.expect β σ n (fun z => overlap z ^ 2)) := by
  have h : disorderSquare (treeWeight (n := n) β σ)
      (fun x => bond x (i,j) * bond x (k,l)) = HEA.expect β σ n (four i j k l) :=
    integral_congr_ae (ae_of_all _ fun g => four_point (treeWeight β σ g) i j k l)
  rw [h]
  exact (tree_all β σ n).quadruple i j k l

/-- A common threshold at all sizes, all distances, and all tree levels.
On any prescribed neighborhood the mismatch probability is bounded by
its cardinality times half the requested two-point tolerance. -/
theorem uniform {σ ε : ℝ} (hσ : 1/2 < σ) (hu : σ < 1) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ β ≥ B,
      (∀ (L : ℕ) (i j : Fin L), 1 - ε < cycleG β σ i j ∧
        ∀ T, expect true β σ (fun _ => 1) (localMiss i T) ≤ (T.card:ℝ) * (ε/2)) ∧
      (∀ (n : ℕ) (i j : Fin (HEA.size n)), 1 - ε < treeG β σ i j ∧
        ∀ T, HEA.expect β σ n (localMiss i T) ≤ (T.card:ℝ) * (ε/2)) := by
  obtain ⟨b,hb⟩ := order_all (by linarith : 0 ≤ σ) hu (by positivity : 0 < ε/2)
  obtain ⟨c,hc,ht⟩ := HEA.low_temperature hσ hu (by positivity : 0 < ε/2)
  refine ⟨max b c, hc.trans_le (le_max_right _ _), ?_⟩
  intro β hβ
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hβ
  constructor
  · intro L i j
    have hn : ∑ _ : Spin L, (1 : ℝ) ≠ 0 :=
      (Finset.sum_pos (fun _ _ => zero_lt_one) Finset.univ_nonempty).ne'
    have h := (hb β h₁ L (Nat.zero_lt_of_lt i.isLt) true (fun _ => 1)
      (fun _ => zero_le_one) hn).2.2.1
    refine ⟨by linarith [cycle β σ i j],fun T => ?_⟩
    exact ((cycle_all β σ).localSet i T).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · intro n i j
    have h := (ht β h₂ n).2.2.1
    refine ⟨by linarith [tree β σ i j],fun T => ?_⟩
    exact ((tree_all β σ n).localSet i T).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end
end Transitive
