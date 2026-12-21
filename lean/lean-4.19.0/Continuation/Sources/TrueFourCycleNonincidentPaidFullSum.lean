module

public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Exp
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

/-- First appearance of the fourth root pays the extra p. The price does
not require reserving an extra late window for each old-label collision. -/
theorem nonincident_sparse_roster_sum_with_omissions
    (n p θ C : ℝ) (r cap oldCap skipCap : ℕ)
    (hp : 0≤p) (hθ : 0≤θ) (hC : 0≤C) (hDensity : 1≤n*p^2)
    (M : ℕ→ℕ→ℝ)
    (hCount : ∀ l≤cap,∀ b≤oldCap,b≤l →
      M l b≤(((skipCap+1)*(cap+1)^skipCap:ℕ):ℝ)*(3^l*((cap+4:ℕ):ℝ)^(2*oldCap)*n^(l-b))) :
    (∑ l∈Finset.range (cap+1), ∑ b∈(Finset.range (oldCap+1)).filter (fun b=>b≤l),
      M l b * p^(r+2*(l-b)+1) * (C^skipCap*θ^l/(l.factorial:ℝ))) ≤
      ((oldCap+1:ℕ):ℝ) * (((skipCap+1)*(cap+1)^skipCap:ℕ):ℝ) * ((cap+4:ℕ):ℝ)^(2*oldCap) *
        p^(r+1) * C^skipCap * Real.exp (3*(n*p^2)*θ) := by
  let K : ℝ := (((skipCap+1)*(cap+1)^skipCap:ℕ):ℝ)*((cap+4:ℕ):ℝ)^(2*oldCap)*p^(r+1)*C^skipCap
  have hK : 0≤K := by dsimp [K]; positivity
  have hOne (l b : ℕ) (hl : l≤cap) (hb : b≤oldCap) (hbl : b≤l) :
      M l b * p^(r+2*(l-b)+1)*(C^skipCap*θ^l/(l.factorial:ℝ)) ≤
        K*((3*(n*p^2)*θ)^l/(l.factorial:ℝ)) := by
    have hPow : (n*p^2)^(l-b)≤(n*p^2)^l :=
      pow_le_pow_right₀ hDensity (Nat.sub_le _ _)
    calc
      _ ≤ ((((skipCap+1)*(cap+1)^skipCap:ℕ):ℝ)*(3^l*((cap+4:ℕ):ℝ)^(2*oldCap)*n^(l-b)))*p^(r+2*(l-b)+1)*
          (C^skipCap*θ^l/(l.factorial:ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (hCount l hl b hb hbl) (by positivity)
      _ = K * (3^l*(n*p^2)^(l-b)*θ^l/(l.factorial:ℝ)) := by
        rw [show r+2*(l-b)+1=r+1+2*(l-b) by omega,pow_add,pow_mul,mul_pow]
        dsimp [K]
        ring
      _ ≤ _ := by
        rw [mul_pow (3*(n*p^2)) θ, mul_pow (3 : ℝ) (n*p^2)]
        apply mul_le_mul_of_nonneg_left _ hK
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hPow (by positivity)
  have hSum (l : ℕ) (hl : l∈Finset.range (cap+1)) :
      (∑ b∈(Finset.range (oldCap+1)).filter (fun b=>b≤l),
        M l b*p^(r+2*(l-b)+1)*(C^skipCap*θ^l/(l.factorial:ℝ))) ≤
      ((oldCap+1:ℕ):ℝ)*K*((3*(n*p^2)*θ)^l/(l.factorial:ℝ)) := by
    have hCard : ((Finset.range (oldCap+1)).filter (fun b=>b≤l)).card≤oldCap+1 := by
      simpa using Finset.card_le_card (Finset.filter_subset (fun b=>b≤l) (Finset.range (oldCap+1)))
    calc
      _ ≤ ∑ _b∈(Finset.range (oldCap+1)).filter (fun b=>b≤l),
          K*((3*(n*p^2)*θ)^l/(l.factorial:ℝ)) := by
        apply Finset.sum_le_sum
        intro b hb
        obtain ⟨hbr,hbl⟩ := Finset.mem_filter.mp hb
        exact hOne l b (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
          (Nat.le_of_lt_succ (Finset.mem_range.mp hbr)) hbl
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_assoc ((oldCap+1:ℕ):ℝ) K]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard)
          (mul_nonneg hK (by positivity))
  calc
    _ ≤ ∑ l∈Finset.range (cap+1), ((oldCap+1:ℕ):ℝ)*K*
        ((3*(n*p^2)*θ)^l/(l.factorial:ℝ)) := Finset.sum_le_sum hSum
    _ = ((oldCap+1:ℕ):ℝ)*K*
      (∑ l∈Finset.range (cap+1),(3*(n*p^2)*θ)^l/(l.factorial:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ ((oldCap+1:ℕ):ℝ)*K*Real.exp (3*(n*p^2)*θ) :=
      mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)
    _ = _ := by dsimp [K]; ring

end
end JSP960.TrueFourCycle
