module

public import ZigzagPosMomLedgerBound
@[expose] public section

/-! The cutoff follows the exact cost of doubling the field. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
open Hazard
variable {n c b k l f : ℕ} {V W : Block n} {P Q : Finset (Block n)}
  {Z : Finset (Label n (c+1))} {Y : Finset (Label n b)} {G : Graph n}
  {E F : ER.Edges n} {t u : EdgeField n} {η M : ℝ}

set_option maxHeartbeats 750000 in
theorem tail_bound (h : Conditions n (c+1) η) (g : Typical G (c+1))
    (p : Admitted (seen G (c+1)) V P k) :
    let Y := seen G (c+1)
    tailCost Y (internal P) (drift (slotField V (internal P).card)) (exp (clipLog Y V P)) ≤ η := by
  intro Y
  let H := Zigzag.holes Y
  let U := topFamily P c H
  let j := (topBlocks P c).card
  let t := slotField V (internal P).card
  let ξ := extension n c j
  have pack : Pack U ((internal P ∪ internal P) \ H) c := by
    rw [Finset.union_self]
    exact (p.valid h).pack
  have sc : U.card ≤ 2*n := (p.family.trans p.top).trans (by omega)
  have gap : (j:ℝ)-U.card ≤ 2*(n:ℝ)^(0.4:ℝ) + bandCap n (c+1) := by
    have one : j ≤ U.card + holeLimit n :=
      (count_top_family p.part H).trans (Nat.add_le_add_left p.meet _)
    have t : (j:ℝ) ≤ (U.card:ℝ)+holeLimit n := by exact_mod_cast one
    have q : (holeLimit n:ℝ) ≤ (n:ℝ)^(0.4:ℝ) := by simpa only [holeLimit,show (0.40:ℝ)=0.4 by norm_num] using Nat.floor_le (show 0 ≤ (n:ℝ)^(0.4:ℝ) by positivity)
    have nn : 0 ≤ bandCap n (c+1) := by unfold bandCap;positivity
    linarith only [t,q,nn,Nat.cast_nonneg (α:=ℝ) (holeLimit n)]
  have e := excess_bound h g p p pack sc gap
  simp only [Finset.union_self] at e
  refine (tail_graph g.ok h.fits (p.valid h) (p.add p h) ξ (clipLog Y V P)).trans ?_
  apply (Real.le_log_iff_exp_le h.pos).mp
  have de := deficit_bound h g p
  unfold clipLog
  dsimp only [ξ,j,U,H,Y] at *
  linarith only [h.tail,de,e]

#print axioms tail_bound

end Response.Zigzag.Replica.FibreRepair.Transition
