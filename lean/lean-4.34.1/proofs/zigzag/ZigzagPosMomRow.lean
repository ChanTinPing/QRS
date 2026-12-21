module

public import ZigzagPosMomScale
@[expose] public section

/-! The exponential series for the small cells pays at most one
local score. This estimate holds for an arbitrary first placement. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

variable {n b k x f K : ℕ} {P Q : Finset (Block n)} {V : Block n}

def crossCells (V : Block n) (P Q : Finset (Block n)) (τ : Equiv.Perm V) :=
  activeCells V (fun i : restrictRows V P => i.val) (fun j : Q => j.val) τ

def crossKernel (P Q : Finset (Block n)) (b : ℕ) (T β : ℝ) :=
  let g := (internal P ∩ internal Q).card
  exp (2*T*g)*(exp (2*β*(topBlocks P b ∩ topBlocks Q b).card)*(2:ℝ)^g)

def rowCost (x b k K : ℕ) :=
  (K:ℝ)^2/x + 8*(b:ℝ)^2*K/x + (∑ j ∈ Ico 3 b, scaledPlacementTerm x b j)
    + 4*topTilt x k b*topPoissonMean x k b

theorem local_pairs (V : Block n) (pd : (P : Set (Block n)).PairwiseDisjoint id) :
    pairRows V (fun i : restrictRows V P => i.val) = (internal P ∩ inside V).card := by
  rw [← restrictRows_internal,← pairColumns_eq_internal _ (restrictRows_disjoint V P pd)]
  unfold pairRows pairColumns
  refine sum_congr rfl fun i _ => ?_
  rw [inter_eq_left.mpr (restrictRows_subset V P _ i.property)]

theorem local_pair_cost {r : ℕ} (hx : 2 ≤ x) :
    2*(r:ℝ)*f/(x:ℝ)^2 ≤ localT x f*r := by
  have xp : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have np : (0:ℝ) < (ER.pairs x).card :=
    (by positivity : 0 < (x:ℝ)^2/4).trans_le (pair_count_lower hx)
  unfold localT
  rw [div_mul_eq_mul_div]
  refine (div_le_div_iff₀ (by positivity) np).mpr ?_
  exact (mul_le_mul_of_nonneg_left (pair_count_upper x)
    (show (0:ℝ) ≤ 2*r*f by positivity)).trans_eq (by ring)

theorem local_top_cost {r : ℕ} (rk : r ≤ k) (small : 2*topTilt x k b ≤ 1) :
    exp (2*topTilt x k b)*((r:ℝ)*k/expected x b) ≤
      topTilt x k b*r + 4*topTilt x k b*topPoissonMean x k b := by
  let β := topTilt x k b
  have bn : 0 ≤ β := localTilt_nonneg _ _ _
  have a := Real.abs_exp_sub_one_le (show |2*β| ≤ 1 by rw [abs_of_nonneg (by positivity)]; exact small)
  rw [abs_of_nonneg (show 0 ≤ 2*β by positivity)] at a
  have e : (r:ℝ)*k/expected x b = β*r := by unfold β; rw [localTilt_eq]; ring
  have z : β*r ≤ topPoissonMean x k b := by
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rk) bn).trans_eq ?_
    unfold β
    rw [localTilt_eq,topPoissonMean_expected]
    ring
  rw [e]
  change exp (2*β)*(β*r) ≤ β*r + 4*β*topPoissonMean x k b
  linarith only [mul_le_mul_of_nonneg_right ((le_abs_self _).trans a)
      (show 0 ≤ β*r by positivity),mul_le_mul_of_nonneg_left z bn]

theorem cross_edge_charge
    (qv : ∀ D ∈ Q, D ⊆ V) (pd : (P : Set (Block n)).PairwiseDisjoint id)
    (qd : (Q : Set (Block n)).PairwiseDisjoint id) (pc : ∀ D ∈ P, D.card ≤ b)
    (hx : 2 ≤ x) (hf : (f:ℝ) ≤ (x:ℝ)*b) (σ : Equiv.Perm V)
    (occ : cellOccupancy (crossCells V P Q σ) ≤ K) :
    2*localT x f*(internal P ∩ internal (Slots.rename σ.symm Q)).card ≤
      8*(b:ℝ)^2*K/x := by
  have cap (c : CellWitness (restrictRows V P) Q (Fin n)) (h : c ∈ crossCells V P Q σ) :
      (cellVertices c).card ≤ b := by
    have e := (cellCatalogue_mem V _ c).mp (mem_filter.mp h).1
    exact (card_le_card (e.1.trans inter_subset_left)).trans
      (restrictRows_card_le V P pc _ (cellRow c).property)
  have h := (cellPairCount_le_width _ _ cap).trans (Nat.mul_le_mul_left _ occ)
  rw [crossResidue_cellPairCount V P Q qv pd qd σ]
  have s := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_mul] at s
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (localT_le hx hf) (by norm_num : (0:ℝ) ≤ 2))
    s (by positivity) (by positivity)).trans_eq ?_
  ring

set_option maxHeartbeats 920000 in
theorem cross_row_small (vx : V.card = x)
    (qv : ∀ D ∈ Q, D ⊆ V) (pd : (P : Set (Block n)).PairwiseDisjoint id)
    (qd : (Q : Set (Block n)).PairwiseDisjoint id) (pc : ∀ D ∈ P, D.card ≤ b)
    (qc : ∀ D ∈ Q, D.card ≤ b) (pk : (topBlocks P b).card = k) (qk : (topBlocks Q b).card = k)
    (qf : (internal Q).card = f) (hb : 3 ≤ b) (hx : b < x) (hf : (f:ℝ) ≤ (x:ℝ)*b)
    (small : 2*topTilt x k b ≤ 1) (room : 2*K ≤ x) (Ω : Finset (Equiv.Perm V))
    (occ : ∀ σ ∈ Ω, cellOccupancy (crossCells V P Q σ) ≤ K) :
    (∑ σ ∈ Ω, crossKernel P (Slots.rename σ.symm Q) b (localT x f) (topTilt x k b)) ≤
      exp (localScore P V b (localT x f) (topTilt x k b)+rowCost x b k K)*x.factorial := by
  let β := topTilt x k b
  let U (σ : Equiv.Perm V) := exp (2*β*(topMatches V (topBlocks P b) (topBlocks Q b) σ).card)*
    (2:ℝ)^(internal P ∩ internal (Slots.rename σ.symm Q)).card
  let E := 8*(b:ℝ)^2*K/x
  have z (σ : Equiv.Perm V) (hσ : σ ∈ Ω) :
      crossKernel P (Slots.rename σ.symm Q) b (localT x f) β ≤ exp E*U σ := by
    unfold crossKernel U
    rw [topBlocks_rename,topMatches_eq_inter_rename]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (cross_edge_charge qv pd qd pc (by omega) hf σ (occ σ hσ))) (by positivity)
  have q := crossResidue_lowPlacement_small_le V P Q hb (by omega) (by omega : 2*K ≤ V.card)
    qv pc qc pd qd (localTilt_nonneg x k b) Ω occ
  dsimp only at q
  rw [local_pairs V pd,pairColumns_eq_internal Q qd,qf,qk,vx] at q
  rw [div_le_iff₀ (by positivity)] at q
  refine (sum_le_sum z).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left q (exp_pos _).le).trans ?_
  rw [← mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  have pic : (containedTop P V b).card ≤ k := (card_le_card (filter_subset _ _)).trans_eq pk
  have lc := local_top_cost pic small
  unfold containedTop at lc
  unfold localScore rowCost containedTop E
  linarith only [lc,local_pair_cost (r:=(internal P ∩ inside V).card) (f:=f) (show 2 ≤ x by omega)]

#print axioms cross_row_small

end Response.Zigzag.Replica.FibreRepair
