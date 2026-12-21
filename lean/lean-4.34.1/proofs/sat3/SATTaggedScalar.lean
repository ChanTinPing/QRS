module

public import SATTaggedExps
@[expose] public section

/-! Each scalar ticket uses a positive common denominator and signed
integer numerators. The zero argument for Ψ is verified separately. -/
namespace Response.SATSign.Tagged.Packing
open Real

def expCheck (x m l u s n : ℕ) :=
  decide (0 < m ∧ 0 < s ∧ 0 < n ∧ x ≤ m ∧
    (l:ℤ) * den n m ≤ lower x m n * s ∧ upper x m n * s ≤ (u:ℤ) * den n m)

def psiCheck (x m l u s n : ℕ) :=
  decide (0 < m ∧ 0 < s ∧ 0 < n ∧ x ≤ m ∧
    ((x = 0 ∧ l ≤ s ∧ s ≤ u) ∨ (0 < x ∧
    (l:ℤ)*x*den n m ≤ (den n m-upper x m n)*s*m ∧
    (den n m-lower x m n)*s*m ≤ (u:ℤ)*x*den n m)))

theorem exp_valid {x m l u s n : ℕ} (h : expCheck x m l u s n = true) :
    (l:ℝ)/s ≤ exp (-(x:ℝ)/m) ∧ exp (-(x:ℝ)/m) ≤ (u:ℝ)/s := by
  rw [expCheck,decide_eq_true_eq] at h
  obtain ⟨hm,hs,hn,hx,hl,hu⟩ := h
  have hl' := Int.cast_le (R:=ℝ) |>.mpr hl
  have hu' := Int.cast_le (R:=ℝ) |>.mpr hu
  simp only [Int.cast_mul,Int.cast_natCast] at hl' hu'
  obtain ⟨h₁,h₂⟩ := exp_price hm hn hx
  rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  constructor <;> apply le_of_mul_le_mul_right _ (den_pos hm hn)
  · linarith only [hl',mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg s)]
  · linarith only [hu',mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg s)]

theorem psi_valid {x m l u s n : ℕ} (h : psiCheck x m l u s n = true) :
    (l:ℝ)/s ≤ highBluePsi ((x:ℝ)/m) ∧ highBluePsi ((x:ℝ)/m) ≤ (u:ℝ)/s := by
  rw [psiCheck,decide_eq_true_eq] at h
  obtain ⟨hm,hs,hn,hx,hh⟩ := h
  rcases hh with ⟨rfl,hl,hu⟩ | ⟨hx₀,hl,hu⟩
  · simp only [highBluePsi,Nat.cast_zero,zero_div,ite_true]
    rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity),one_mul]
    exact ⟨Nat.cast_le.mpr hl,Nat.cast_le.mpr hu⟩
  have hl' := Int.cast_le (R:=ℝ) |>.mpr hl
  have hu' := Int.cast_le (R:=ℝ) |>.mpr hu
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_sub] at hl' hu'
  obtain ⟨h₁,h₂⟩ := exp_price hm hn hx
  rw [highBluePsi,ite_eq_right (by positivity : (x:ℝ)/m ≠ 0)]
  rw [neg_div] at h₁ h₂
  constructor
  · field_simp
    apply le_of_mul_le_mul_right _ (den_pos hm hn)
    linarith only [hl',mul_le_mul_of_nonneg_right h₂
      (by positivity : (0:ℝ) ≤ (s:ℝ)*m)]
  · field_simp
    apply le_of_mul_le_mul_right _ (den_pos hm hn)
    linarith only [hu',mul_le_mul_of_nonneg_right h₁
      (by positivity : (0:ℝ) ≤ (s:ℝ)*m)]

#print axioms exp_valid
#print axioms psi_valid
end Response.SATSign.Tagged.Packing