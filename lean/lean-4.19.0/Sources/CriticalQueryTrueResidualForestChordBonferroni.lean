module

public import CriticalQueryTrueResidualForestTiltedEndpoint
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {Ω : Type*}

def chordAlternating (z m : ℕ) : ℝ :=
  ∑ j ∈ range (m+1),(-1:ℝ)^j*(z.choose j:ℝ)

theorem chordAlternating_succ (z m : ℕ) :
    chordAlternating (z+1) m=(-1:ℝ)^m*(z.choose m:ℝ) := by
  induction m with
  | zero => simp [chordAlternating]
  | succ m ih =>
    unfold chordAlternating
    rw [sum_range_succ]
    change chordAlternating (z+1) m + (-1:ℝ)^(m+1)*((z+1).choose (m+1):ℝ)=_
    rw [ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring

theorem chordAlternating_zero (m : ℕ) : chordAlternating 0 m=1 := by
  induction m with
  | zero => simp [chordAlternating]
  | succ m ih =>
    unfold chordAlternating
    rw [sum_range_succ]
    change chordAlternating 0 m + (-1:ℝ)^(m+1)*(Nat.choose 0 (m+1):ℝ)=_
    rw [ih,Nat.choose_eq_zero_of_lt (by omega : 0<m+1)]
    simp

theorem chord_absence_truncated_pointwise (z m : ℕ) :
    |(if z=0 then (1:ℝ) else 0)-chordAlternating z m| ≤ (z.choose (m+1):ℝ) := by
  cases z with
  | zero => simp [chordAlternating_zero]
  | succ z =>
    simp only [Nat.succ_ne_zero,ite_false,zero_sub,abs_neg,chordAlternating_succ,abs_mul,abs_pow,
      abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (show (0:ℝ) ≤ (z.choose m:ℝ) from Nat.cast_nonneg _)]
    rw [Nat.choose_succ_succ,Nat.cast_add]
    exact le_add_of_nonneg_right (by positivity)

/-- Finite Bonferroni with the exact first omitted factorial moment and no
independence assumption on the chord indicators. -/
theorem chord_absence_truncated_expectation (O : Finset Ω) (w : Ω→ℝ) (Z : Ω→ℕ) (m : ℕ)
    (hw : ∀ x∈O,0≤w x) :
    |forestExpect O w (fun x=>if Z x=0 then 1 else 0)-
        (∑ j ∈ range (m+1),(-1:ℝ)^j*forestExpect O w (fun x=>(Nat.choose (Z x) j:ℝ)))|≤
      forestExpect O w (fun x=>(Nat.choose (Z x) (m+1):ℝ)) := by
  have he : (∑ j ∈ range (m+1),(-1:ℝ)^j*forestExpect O w (fun x=>(Nat.choose (Z x) j:ℝ))) =
      forestExpect O w (fun x=>chordAlternating (Z x) m) := by
    simp only [forestExpect,chordAlternating,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro j hj
    ring
  rw [he]
  unfold forestExpect
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x hx
  calc
    _ = w x*|(if Z x=0 then (1:ℝ) else 0)-chordAlternating (Z x) m| := by
      rw [←mul_sub,abs_mul,abs_of_nonneg (hw x hx)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (chord_absence_truncated_pointwise (Z x) m) (hw x hx)

end
end JSP960.CriticalQuery.FixedSample
