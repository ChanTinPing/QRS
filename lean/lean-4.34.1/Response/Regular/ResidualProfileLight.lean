module

public import Response.Regular.ResidualWeightPayment
public import Response.Regular.ResidualLight
@[expose] public section

open Finset Real Equiv Response.ER Response.ER.Profile Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {k n : ℕ} {p η : ℝ} {g : FixedInput (Fin k) n p}

theorem profile_light (P : StarProfile V E g η) {x : StarTape V (Fin k) (n+1)}
    (h : x ∈ typeSet V P.t) (φ : E × Bool ≃ V × Fin (n+1))
    (N : 0 < Fintype.card V) (hη : η ≤ 1) (u : 0 < 1-2*p) (r : weightScale k n p ≤ 1) :
    Light Prod.fst (join x) (wilds x) (size x) := by
  refine light x fun c => ?_
  have t (i) := (Twin.empirical_compare P h N (cost_nn c i)).2
  have v (i) : Probe.avg g.law (cost c i) ≤ 2*k*loadCost k n p / Z p k (n+1) := by
    have e := weighted_hit g u i c
    rw [Fintype.card_fin] at e
    exact e
  have e := sum_le_sum (s:=univ) (fun i _ =>
    (t i).trans (mul_le_mul_of_nonneg_left (v i) (exp_pos η).le))
  rw [← sum_div,sum_comm,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    div_le_iff₀ (by positivity),mul_comm _ (Fintype.card V:ℝ)] at e
  push_cast at e
  have lo := wild_floor P h φ
  rw [Fintype.card_fin] at lo
  refine e.trans ((mul_le_mul_of_nonneg_left (weight_payment g hη u r) (Nat.cast_nonneg _)).trans ?_)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right lo (by norm_num)

end Response.Regular.Residual
