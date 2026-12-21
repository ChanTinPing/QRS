module

public import Response.Regular.StarSetCost
public import Response.Regular.MaskedBase
public import Response.Regular.TransferDeriv
@[expose] public section

noncomputable section
namespace Response.Regular

theorem abs_mixed (f : Bool → Bool → ℝ) (s t : Bool) :
    |mixedDifference f s t| ≤ ∑ x : Bool × Bool, |f x.1 x.2| := by
  cases s <;> cases t <;>
    simp [mixedDifference,pinDifference,Fintype.sum_prod_type] <;>
    linarith [abs_nonneg (f true false),abs_nonneg (f false true),abs_nonneg (f true true),
      abs_sub (f true false) (f false false),abs_sub (f false true) (f false false),
      abs_sub (f true true) (f false true),
      abs_sub (f true true-f false true) (f true false-f false false)]

variable {C : Type*} [Fintype C] [DecidableEq C] {p : ℝ}

def maskVariation (p : ℝ) (T : Labels C → Labels C → ℝ) (a : Labels C) :=
  4 * ∑ j : Bool × Bool, ∑ b, |rowShift p T (mask a j) b|

theorem gradient_crude (hp : 0 < p) (hl : p ≤ 1/2) (small : Fintype.card C*p < 1)
    (T : Labels C → Labels C → ℝ) (a : Labels C) {M : ℝ} (hm : 1 ≤ M)
    (I J : Finset (Option C)) : pinGradient p T a M I J ≤ maskVariation p T a := by
  let c := slotStamp Prod.fst Prod.snd I J
  let w := stampMass Prod.fst Prod.snd I J (slotShift p T a)
  have e : (∑ b, |w b|) = ∑ t, fiber c (fun b => |w b|) t := by
    simpa using integrate_fiber c (fun b => |w b|) (fun _ => 1)
  refine le_trans (b := ∑ b, |w b|) ?_ ?_
  · rw [e]
    refine Finset.sum_le_sum fun t _ => ?_
    apply le_trans (div_le_self (abs_nonneg _) (one_le_pow₀ hm))
    unfold fiber
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => by split <;> simp [w, *]
  unfold maskVariation
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => (abs_mixed _ _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨u,v⟩ := masked_base hp hl small a b j.1 j.2
  have m := (masked_base hp hl small (mask a j) b false false).1
  change |letterBase p a b * (T (mask a j) b-1)| ≤ 4 *
    |letterBase p (mask a j) b * (T (mask a j) b-1)|
  rw [abs_mul,abs_mul,abs_of_nonneg u,abs_of_nonneg m,← mul_assoc]
  exact mul_le_mul_of_nonneg_right v (abs_nonneg _)

end Response.Regular
