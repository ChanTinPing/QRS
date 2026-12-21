module

public import Response.Regular.RepairScalar
@[expose] public section

open Finset Real Equiv Response.ER Response.ER.Profile Response.Regular.SelfClass Response.Regular.Repair
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {k n : ℕ} {p η : ℝ} {g : FixedInput (Fin k) n p}

theorem penalty_bound (P : StarProfile V E g η) {x : StarTape V (Fin k) (n+1)}
    (h : x ∈ typeSet V P.t) (φ : E × Bool ≃ V × Fin (n+1))
    (N : 0 < Fintype.card V) (hη : η ≤ 1) (u : 0 < 1-2*p)
    (r : listScale k n p * weightScale k n p ≤ 1/100)
    (many : 2 ≤ ((wilds x).card:ℝ)) :
    target (wilds x) (penalty Prod.fst (join x) (wilds x)) ≤ (wilds x).card / (100:ℝ) := by
  have a : 0 < 1-k*p := by simpa only [plantedLetter,Fintype.card_fin] using g.letter none
  have z0 := g.star_pos
  rw [Fintype.card_fin] at z0
  have top := hits_cap P h N
  have lo := wild_floor P h φ
  rw [Fintype.card_fin] at top lo
  have cost0 : 0 ≤ (Fintype.card V:ℝ)*weightCost k n p η := by
    unfold weightCost loadCost
    positivity
  have e : ∀ c, (∑ v, ∑ j, cost c j (x v)) ≤ Fintype.card V*weightCost k n p η := by
    intro c
    have t (i) := (Twin.empirical_compare P h N (cost_nn c i)).2
    have v (i) : Probe.avg g.law (cost c i) ≤ 2*k*loadCost k n p / Z p k (n+1) := by
      have e := weighted_hit g u i c
      rw [Fintype.card_fin] at e
      exact e
    have y := sum_le_sum (s:=univ) (fun i _ =>
      (t i).trans (mul_le_mul_of_nonneg_left (v i) (exp_pos η).le))
    rw [← sum_div,sum_comm,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
      div_le_iff₀ (by positivity),mul_comm _ (Fintype.card V:ℝ)] at y
    push_cast at y
    exact y
  have t := penalty_sum (P.live h) cost0 top e
  rw [Fintype.card_fin] at t
  exact (div_le_div_of_nonneg_right t (by linarith : 0 ≤ ((wilds x).card:ℝ)-1)).trans
    (penalty_scalar g hη u r lo many (Nat.cast_nonneg _))

end Response.Regular.Residual
