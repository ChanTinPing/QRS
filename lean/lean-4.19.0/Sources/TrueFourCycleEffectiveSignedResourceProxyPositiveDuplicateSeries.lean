module

public import TrueFourCycleEffectiveMixedPositiveOccupiedDuplicate
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

/-- Absolute independent-overlap sector: the duplicate physical segment
has positive length and therefore its generating series pays one
explicit factor. The duplicated segment is not counted twice in the
support entropy. -/
theorem effective_proxy_positive_duplicate_series (s : Finset ℕ) {a : ℝ}
    (ha : 0≤a) (ha' : a≤1/2) :
    (∑ k∈s,a^(k+1)/((k+1).factorial:ℝ)^2)≤2*a := by
  have hA (k : ℕ) : a^(k+1)/((k+1).factorial:ℝ)^2≤a^(k+1) := by
    have hF : (1:ℝ)≤((k+1).factorial:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (k+1))
    have hQ : (1:ℝ)≤((k+1).factorial:ℝ)^2 := one_le_pow₀ hF
    exact div_le_self (by positivity) hQ
  have hsub : s⊆range (s.sup id+1) := by
    intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hk))
  have H : ∀ n : ℕ,(∑ k∈range n,a^(k+1))≤2*a := by
    intro n
    induction n with
    | zero => simp [ha]
    | succ n ih =>
      have hh : (∑ k∈range (n+1),a^(k+1))=a+a*(∑ k∈range n,a^(k+1)) := by
        rw [Finset.sum_range_succ' (fun k=>a^(k+1)),pow_one,mul_sum]
        rw [add_comm a]
        apply congrArg (fun x=>x+a)
        apply sum_congr rfl
        intro k _
        rw [pow_succ]
        ring
      rw [hh]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left ih ha) _).trans
        (by nlinarith only [mul_le_mul_of_nonneg_left ha' (show 0≤2*a by positivity)])
  exact ((sum_le_sum fun k _=>hA k).trans
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity))).trans (H _)

#print axioms effective_proxy_positive_duplicate_series
end
end JSP960.TrueFourCycle
