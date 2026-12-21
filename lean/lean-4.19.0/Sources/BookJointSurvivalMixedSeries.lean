module

public import BookJointSurvivalRawSupportBound
@[expose] public section

/-! Eliminate the witness-size parameter after annealing continuous
suffixes. The factorial simplex remains in the sum, including for the
capped branch whose last birth has one unpaid prefix-only factor. -/

namespace JSP960.BookJointSurvival
open JSP960.CodegreeMomentAssembly MeasureTheory Set
open scoped BigOperators

theorem mixed_clock_skeleton_series {H : Type*} {X : H → Type*} [∀ h, MeasurableSpace (X h)]
    (prefixes : OutcomeLaw H) (clock : (h : H) → Measure (X h))
    (hFinite : ∀ h, IsFiniteMeasure (clock h))
    (M b : ℕ) (J : Fin M → Type*) [∀ k, Fintype (J k)]
    (A : (h : H) → Set (X h)) (certificate : (Σ k, J k) → (h : H) → Set (X h))
    (ok : (Σ k, J k) → H → Bool)
    {N C p α R β π : ℝ}
    (hN : 0 ≤ N) (hC : 0 ≤ C) (hp : 0 ≤ p) (hα : 0 ≤ α)
    (hR : 1 ≤ R) (hβ : 0 ≤ β) (hπ : 0 ≤ π)
    (hCard : ∀ k : Fin M, (Fintype.card (J k) : ℝ) ≤ (N*C)^k.val*(R+(k.val:ℝ))^b)
    (hCover : ∀ h ∈ prefixes.outcomes, ∀ x ∈ A h, ∃ c, x ∈ certificate c h)
    (hSupport : ∀ c h, ∀ x ∈ certificate c h, ok c h = true)
    (hSpread : ∀ c, prob prefixes (ok c) ≤ π*p^(2*c.1.val))
    (hBound : ∀ c h, h ∈ prefixes.outcomes → ok c h = true →
      (clock h (certificate c h)).toReal ≤ β*α^(c.1.val)/(c.1.val.factorial : ℝ)) :
    mixedClockMass prefixes clock A ≤
      π*β*(R^b*(b.factorial : ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*C*p^2*α))) := by
  classical
  have hh := mixed_clock_cover prefixes clock hFinite A certificate ok
    (fun c => β*α^(c.1.val)/(c.1.val.factorial : ℝ)) hCover hSupport hBound
  have hB := polynomial_exponential_envelope hR (show 0 ≤ N*C*p^2*α by positivity) b M
  have hAg : (∑ c : Σ k, J k, prob prefixes (ok c)*(β*α^c.1.val/(c.1.val.factorial : ℝ))) ≤
      π*β*∑ k : Fin M, (R+(k.val:ℝ))^b*(N*C*p^2*α)^k.val/(k.val.factorial : ℝ) := by
    rw [Fintype.sum_sigma,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    calc
      _ ≤ ∑ _z : J k, (π*p^(2*k.val))*(β*α^k.val/(k.val.factorial : ℝ)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hSpread ⟨k,j⟩) (by positivity)
      _ = (Fintype.card (J k) : ℝ)*((π*p^(2*k.val))*(β*α^k.val/(k.val.factorial : ℝ))) := by simp
      _ ≤ ((N*C)^k.val*(R+(k.val:ℝ))^b)*((π*p^(2*k.val))*(β*α^k.val/(k.val.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_right (hCard k) (by positivity)
      _ = _ := by
        rw [pow_mul,mul_pow,mul_pow,mul_pow]
        ring
  have hSwap : (∑ k : Fin M, (R+(k.val:ℝ))^b*(N*C*p^2*α)^k.val/(k.val.factorial : ℝ)) =
      ∑ k ∈ Finset.range M, (R+(k:ℝ))^b*(N*C*p^2*α)^k/(k.factorial : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ => (R+(k:ℝ))^b*(N*C*p^2*α)^k/(k.factorial : ℝ)) M
  exact hh.trans ((hAg.trans_eq (congrArg (π*β*·) hSwap)).trans
    (mul_le_mul_of_nonneg_left hB (mul_nonneg hπ hβ)))

/-- The number of static codes for one capped stratum costs the one
additional fresh vertex; the old and new extra counts only affect
polynomial factors. -/
theorem capped_entropy_polynomial_le (n r b j k c q : ℕ)
    (hq : 1 ≤ q) (hJK : j+k=q) :
    Fintype.card (CappedShapeCode n r b j k (c*q)) ≤
      n*(27^3*n)^b*(27^c*(2*(r+b+q+1))^(2*c+3))^q := by
  rw [capped_shape_code_card]
  let T := 2*(r+b+q+1)
  have hR1 : r+j+1 ≤ T := by dsimp [T]; omega
  have hR2 : 2*r+b ≤ T := by dsimp [T]; omega
  have hR3 : r+2*b+j+1 ≤ T := by dsimp [T]; omega
  have hR4 : r+2*b+j ≤ T := by dsimp [T]; omega
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hExp : c*q+(2*j+k)+c*q+1 ≤ (2*c+3)*q := by
    rw [show (2*c+3)*q = c*q+c*q+(q+q+q) by ring]
    omega
  have hP : T^(c*q)*T^(2*j+k)*T^(c*q)*T ≤ (T^(2*c+3))^q := by
    nth_rw 4 [← pow_one T]
    rw [← pow_add,← pow_add,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right hT hExp
  calc
    _ ≤ 27^(3*b+c*q)*n^(b+1)*T^(c*q)*T^(2*j+k)*T^(c*q)*T :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hR1 _)) (Nat.pow_le_pow_left hR2 _)) (Nat.pow_le_pow_left hR3 _)) hR4
    _ = 27^(3*b+c*q)*n^(b+1)*(T^(c*q)*T^(2*j+k)*T^(c*q)*T) := by ring
    _ ≤ _ * (T^(2*c+3))^q := Nat.mul_le_mul_left _ hP
    _ = _ := by
      change _ = n*(27^3*n)^b*(27^c*T^(2*c+3))^q
      rw [mul_pow (27^3) n b,mul_pow (27^c) (T^(2*c+3)) q,
        ← pow_mul 27 3 b,← pow_mul 27 c q,pow_add 27,pow_succ n]
      ring

end JSP960.BookJointSurvival
