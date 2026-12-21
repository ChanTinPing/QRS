module

public import Response.Regular.RepairMass
public import Response.Regular.RepairDecrease
public import Response.Regular.RepairReserve
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Repair

variable {W V : Type} [DecidableEq W] [Fintype V] (src : W → V)
    (R : W → W → Prop) (U : Finset W) (q : W → W)

def choices := (U ×ˢ U).filter fun z => src z.1 ∈ region src R U q (src z.2)

omit [DecidableEq W] in
theorem socket_sum {d : ℕ} (deg : ∀ v, (sockets src U v).card ≤ d)
    {f : V → ℝ} (pos : ∀ x, 0 ≤ f x) :
    (∑ i ∈ U, f (src i)) ≤ d * ∑ x, f x := by
  calc
    _ = ∑ x, ∑ i ∈ sockets src U x, f x := by
      simp only [sockets,sum_filter]
      rw [sum_comm (t:=U)]
      simp
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun x _ => by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (deg x)) (pos x)

theorem choice_bound {d : ℕ} (deg : ∀ v, (sockets src U v).card ≤ d) :
    ((choices src R U q).card:ℝ) ≤ (d:ℝ)^2 * mass src R U q := by
  rw [choices,card_filter,sum_product,Nat.cast_sum]
  have h (x) : (∑ i ∈ U, if src i ∈ region src R U q x then (1:ℝ) else 0) ≤
      d * ((region src R U q x).card:ℝ) := by
    refine le_trans (socket_sum src U deg
      (f:=fun y => if y ∈ region src R U q x then 1 else 0) (by intro; positivity)) ?_
    simp
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun a _ => h (src a)) ?_
  rw [← mul_sum,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (socket_sum src U deg
    (f:=fun y => ((region src R U q y).card:ℝ)) (fun _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end Response.Regular.Repair
