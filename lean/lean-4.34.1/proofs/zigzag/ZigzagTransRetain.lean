module

public import ZigzagTransWeighted
@[expose] public section

/-! Markov clipping of the admissible permutations, relative to the exact
exponential normalizer of the one-hole weight. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {c : ℕ} {Z : Finset (Label n (c+1))}


def costLimit (n : ℕ) := (n:ℝ)^(-0.1:ℝ)

def retained (Z : Finset (Label n (c+1))) (V : Block n) (P : Finset (Block n)) (H : ER.Edges n) :=
  (good V P H (holeLimit n)).filter fun σ => cost Z (rename σ.symm P) ≤ costLimit n

def totalMass (V : Block n) (P : Finset (Block n)) (H : ER.Edges n) : ℝ :=
  V.card.factorial * exp (mean V P H)

def keptMass (Z : Finset (Label n (c+1))) (V : Block n) (P : Finset (Block n)) (H : ER.Edges n) :=
  ∑ σ ∈ retained Z V P H, weight H P σ

theorem total_pos (V : Block n) (P : Finset (Block n)) (H : ER.Edges n) :
    0 < totalMass V P H := by unfold totalMass; positivity

theorem raw_eq (V : Block n) (P : Finset (Block n)) (H : ER.Edges n) (b : ℕ) :
    rawMass V P H b = exp (overhead n b) * totalMass V P H := by
  rw [rawMass,exp_add,totalMass]
  ring

theorem kept_markov (Z : Finset (Label n (c+1))) (V : Block n)
    (P : Finset (Block n)) (H : ER.Edges n) :
    costLimit n * (weightSum V P H (holeLimit n) - keptMass Z V P H) ≤
      weighted V P H (fun σ => cost Z (rename σ.symm P)) := by
  unfold weightSum keptMass retained weighted
  rw [sum_filter,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro σ _
  have nn : 0 ≤ weight H P σ := by unfold weight; positivity
  change costLimit n * (weight H P σ - _) ≤ _
  split
  · rw [sub_self,mul_zero]; exact mul_nonneg nn (cost_nn _ _)
  · rename_i h
    rw [sub_zero,mul_comm]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) nn

structure Clipping (n b : ℕ) : Prop where
  wide : Wide n
  good : Cover.Good n b
  fall : expected n (b+1) ≤ expected n b
  positive : 0 ≤ Cover.subtotal n b 2 0
  small : costBound n b * exp (overhead n b) ≤ costLimit n * tolerance n
  normal : ∀ (V : Block n) (P : Finset (Block n)) (H : ER.Edges n) (k : ℕ),
    Placement V P H b k → (1-2*tolerance n)*V.card.factorial*exp (mean V P H) ≤
      weightSum V P H (holeLimit n)
  occupied : ∀ (V : Block n) (P : Finset (Block n)) (k : ℕ),
    P ∈ parts V b k → 949*n ≤ 1000*V.card → Occupancy V P b

theorem kept_lower (t : Clipping n (c+1)) (p : Placement V P H (c+1) k)
    (hv : 949*n ≤ 1000*V.card) (hh : H ⊆ Zigzag.holes Z)
    (hd : dirt Z ≤ (n:ℝ)^(0.7:ℝ)) :
    (1-3*tolerance n)*totalMass V P H ≤ keptMass Z V P H := by
  have h := (kept_markov Z V P H).trans (weighted_cost t.wide p
    (t.occupied _ _ _ p.part hv) hh t.good t.fall)
  have lim : weightSum V P H (holeLimit n) - keptMass Z V P H ≤ tolerance n * totalMass V P H := by
    have hn : (0:ℝ) < n := Nat.cast_pos.mpr t.wide.large
    apply le_of_mul_le_mul_left _ (show 0 < costLimit n by unfold costLimit; positivity)
    rw [raw_eq,← mul_assoc] at h
    rw [← mul_assoc]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (total_pos _ _ _).le)
    exact (mul_le_mul_of_nonneg_right (cost_le_bound t.positive hd) (exp_pos _).le).trans t.small
  have lo := t.normal _ _ _ _ p
  rw [mul_assoc] at lo
  change (1-2*tolerance n)*totalMass V P H ≤ _ at lo
  linarith only [lo,lim]
#print axioms kept_lower

end Response.Zigzag.Replica.FibreRepair.Transition
end
