module

public import Response.Regular.ResidualUse
@[expose] public section

open Finset Real Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype C] [LinearOrder C] {n : ℕ} {p η : ℝ} {g : FixedInput C n p}

def A (k n : ℕ) (p η : ℝ) :=
  ((n:ℝ)+1) * (exp η * ((k:ℝ) * ((1-k*p)*(1-2*p)^n) / Z p k (n+1)))

def B (k n : ℕ) (p η : ℝ) :=
  ((n:ℝ)+1) * (exp (-η) * ((1-k*p)*(1-k*p)/q p k))

theorem hits_cap (P : StarProfile V E g η) {x : StarTape V C (n+1)}
    (h : x ∈ typeSet V P.t) (N : 0 < Fintype.card V) (c : C) :
    ((hits x c).card:ℝ) ≤ Fintype.card V * A (Fintype.card C) n p η := by
  let f (i : Fin (n+1)) (y : StarWord C (n+1)) := if use i c y then (1:ℝ) else 0
  have t (i) := (Twin.empirical_compare P h N (f:=f i) (by intro y; unfold f; positivity)).2
  have u (i) : Probe.avg g.law (f i) ≤ (Fintype.card C:ℝ) *
      ((1-Fintype.card C*p)*(1-2*p)^n) / Z p (Fintype.card C) (n+1) := by
    refine le_trans (le_of_eq ?_) (use_bound g i c)
    unfold Probe.avg
    refine sum_congr rfl fun y _ => ?_
    simp only [f,mul_ite,mul_one,mul_zero]
    rfl
  have e := sum_le_sum (s:=univ) (fun i _ =>
    (t i).trans (mul_le_mul_of_nonneg_left (u i) (exp_pos η).le))
  rw [← sum_div,sum_comm,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    div_le_iff₀ (by positivity),mul_comm _ (Fintype.card V:ℝ)] at e
  have m : (hits x c).card = ∑ v, ∑ i, if use i c (x v) then (1:ℕ) else 0 := by
    unfold hits wilds
    rw [filter_filter,card_filter,Fintype.sum_prod_type]
    exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => if_congr Iff.rfl rfl rfl
  rw [m,Nat.cast_sum]
  push_cast at e
  refine le_trans (le_of_eq ?_) e
  refine sum_congr rfl fun v _ => ?_
  simp only [Nat.cast_sum,f,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem wild_floor (P : StarProfile V E g η) {x : StarTape V C (n+1)}
    (h : x ∈ typeSet V P.t) (φ : E × Bool ≃ V × Fin (n+1)) :
    Fintype.card V * B (Fintype.card C) n p η ≤ ((wilds x).card:ℝ) := by
  have t := P.port_type φ h (none,none)
  have e : histogram (tapePort x ∘ φ) (none,none) = (wilds x).card := by
    simp only [hist_sum,Function.comp_apply]
    rw [Equiv.sum_comp φ (fun i => if tapePort x i = (none,none) then (1:ℕ) else 0)]
    rw [wilds,card_filter]
  rw [e,Fintype.card_congr φ,Fintype.card_prod,Fintype.card_fin] at t
  have w := (P.close (none,none)).1
  rw [g.induced,ite_eq_left (by trivial : allowed (none : Option C) none),
    plantedLetter,← inv_mul_le_iff₀ (exp_pos η),← exp_neg] at w
  rw [t,B,← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_left w (by positivity)

end Response.Regular.Residual
