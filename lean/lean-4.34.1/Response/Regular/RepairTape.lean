module

public import Response.Regular.RepairCount
public import Response.Regular.RepairPenaltyBound
public import Response.Regular.ResidualBlockLoss
public import Response.Regular.ResidualCycles
@[expose] public section

open Finset Equiv Real Filter Topology Response.ER.Profile Response.Regular.SelfClass Response.Regular.Repair
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

def budget (k n : ℕ) := 8*k*(4*(n+1)+4)
def multiplier (k n : ℕ) (p η : ℝ) :=
  2*Repair.factor (n+1) (B k n p η/4) (budget k n) (8*constant k n p η)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {k n : ℕ} {p η : ℝ} {g : FixedInput (Fin k) n p}

theorem multiplier_pos (g : FixedInput (Fin k) n p) (η : ℝ) : 0 < multiplier k n p η := by
  have t := floor_pos g η
  exact mul_pos (by norm_num) (Repair.factor_pos _ _ (by positivity) (by unfold constant; positivity))

set_option maxHeartbeats 600000 in
theorem repair (P : StarProfile V E g η) {x : StarTape V (Fin k) (n+1)}
    (h : x ∈ typeSet V P.t) (φ : E × Bool ≃ V × Fin (n+1))
    (N : 0 < Fintype.card V) (hη : η ≤ 1) (u : 0 < 1-2*p) (b : weightScale k n p ≤ 1)
    (r : listScale k n p * weightScale k n p ≤ 1/100)
    (large : 2+16*((n:ℝ)+1)*budget k n ≤ Fintype.card V * B k n p η) :
    ((pairs φ x).card:ℝ) ≤ multiplier k n p η *
      (forests Prod.fst (join x) (wilds x) (pairs φ x) (mates φ)).card := by
  have z := g.many
  rw [Fintype.card_fin] at z
  have hk : 0 < k := by omega
  have o := P.live h
  have c := floor_pos g η
  have l := profile_light P h φ N hη u b
  have lo := wild_floor P h φ
  rw [Fintype.card_fin] at lo
  have app : Applicable Prod.fst (join x) := by
    constructor
    · intro a b eq
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (Twin.menu (x a.1)).card by
        rw [Twin.menu_size]; exact o _)
      exact ⟨i,hi,by rw [← eq]; exact hi⟩
    · rintro a b ⟨i,j,k⟩
      exact ⟨i,k,j⟩
  have deg : ∀ v, (sockets Prod.fst (wilds x) v).card ≤ n+1 :=
    fun v => by exact_mod_cast degree x v
  have many : 2 ≤ ((wilds x).card:ℝ) :=
    (le_add_of_nonneg_right (by positivity)).trans (large.trans lo)
  unfold multiplier
  refine finite_count (self φ x) Prod.fst (join x) (μ:=B k n p η/4) (K:=budget k n)
    (B:=8*constant k n p η) app deg (by positivity) N
    (by unfold constant; positivity) (by unfold budget; positivity) many ?_ ?_ ?_
    (penalty_bound P h φ N hη u r many)
  · push_cast
    linarith only [lo,large]
  · have t := (self φ x).cycle_mean Prod.fst (join x) (size_one o) l
      (fun i => (show size x i ≤ (Fintype.card (Fin k):ℝ) from Nat.cast_le.mpr (card_le_univ _)))
      (by positivity) (by positivity) (degree x)
    rw [Fintype.card_fin] at t
    refine t.trans_eq ?_
    unfold budget
    push_cast
    ring
  · have t := total_size x
    rw [Fintype.card_fin] at t
    exact (mass_mean (self φ x) Prod.fst (join x) app (size_one o) l c lo t).trans_eq
      (by unfold constant; ring)

end Response.Regular.Residual
