module

public import Response.Regular.PivotGaussian
@[expose] public section

open Real Finset Filter Topology
noncomputable section
namespace Response.Regular.Pivot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n : ℕ}

def quad (p u : X → ℝ) := ∑ x, u x ^ 2 / (2*p x)
def fluct (N : ℕ) (u p : X → ℝ) (x : X) := √(N:ℝ)*(u x-p x)

theorem sandwich {ρ : ℝ} (hp : 0 ≤ ρ) (ht : ρ < 1) (N : ℕ)
    (u p : X → ℝ) (pos : ∀ x, 0 ≤ p x)
    (lo : ∀ x, (1-ρ)*p x ≤ u x) (hi : ∀ x, u x ≤ (1+ρ)*p x) :
    quad p (fluct N u p) / (1+ρ) ≤ N * ∑ x, cost (u x) (p x) ∧
    N * (∑ x, cost (u x) (p x)) ≤ quad p (fluct N u p) / (1-ρ) := by
  have e (x) : (u x-p x)^2/(2*p x)/(1+ρ) ≤ cost (u x) (p x) ∧
      cost (u x) (p x) ≤ (u x-p x)^2/(2*p x)/(1-ρ) := by
    rcases (pos x).eq_or_lt with h|h
    · have a := lo x
      have b := hi x
      have z : u x = 0 := by rw [← h,mul_zero] at a b; exact le_antisymm b a
      simp [cost,z,← h]
    have a := (mul_pos (sub_pos.mpr ht) h).trans_le (lo x)
    obtain ⟨l,r⟩ := quadratic a h
    have d : max (u x) (p x) ≤ (1+ρ)*p x := max_le (hi x) (by nlinarith)
    have f : (1-ρ)*p x ≤ min (u x) (p x) := le_min (lo x) (by nlinarith)
    have eq (a b c : ℝ) : a/b/c = a/(b*c) := by simp only [div_eq_mul_inv,mul_inv]; ring
    rw [eq,eq]
    have ht' := sub_pos.mpr ht
    refine ⟨le_trans ?_ l,r.trans ?_⟩
    · exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    · exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  unfold quad fluct
  simp only [mul_pow,sq_sqrt (Nat.cast_nonneg _),sum_div,mul_sum]
  constructor
  · refine sum_le_sum fun x _ => ?_
    simpa only [← mul_div_assoc] using mul_le_mul_of_nonneg_left (e x).1 (Nat.cast_nonneg (α:=ℝ) N)
  · refine sum_le_sum fun x _ => ?_
    simpa only [← mul_div_assoc] using mul_le_mul_of_nonneg_left (e x).2 (Nat.cast_nonneg (α:=ℝ) N)

end Response.Regular.Pivot
