module

public import TrueFourCycleActualMixedScaffold
public import BookJointSurvivalMixedSeries
@[expose] public section

/-! Numerical annealing of a signed certificate. A bounded number of
unpayed boundary births still pay their actual two-edge prefix price.
Only paid clocks go in the ordered simplex. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.CodegreeMomentAssembly MeasureTheory
open scoped BigOperators
noncomputable section

abbrev PaidNumericCode (n r m d j c J : ℕ) :=
  NumericShapeCode n r (m+d) j c ×
  (Fin (m+d) → Fin J) × (Fin d → Option (Fin (m+d)))

theorem paid_numeric_code_card (n r m d j c J : ℕ) :
    Fintype.card (PaidNumericCode n r m d j c J) ≤
      (27^3*n*J)^(m+d) * (27^c)^j * 2^((2*c+2)*j) *
        (r+d+j+1+m)^((2*c+2)*j+d) := by
  calc
    _ = Fintype.card (NumericShapeCode n r (m+d) j c) * (J^(m+d)*(m+d+1)^d) := by
      change Fintype.card
        (NumericShapeCode n r (m+d) j c × ((Fin (m+d) → Fin J) × (Fin d → Option (Fin (m+d))))) = _
      rw [Fintype.card_prod]
      congr 1
      simp
    _ ≤ ((27^3*n)^(m+d) * (27^c*(2*(r+(m+d)+j+1))^(2*c+2))^j) *
        J^(m+d)*(m+d+1)^d := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_right _ (numeric_entropy_polynomial_le n r (m+d) j c)
    _ ≤ ((27^3*n)^(m+d) * (27^c*(2*(r+(m+d)+j+1))^(2*c+2))^j) *
        J^(m+d)*(r+d+j+1+m)^d := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by
      rw [show r+(m+d)+j+1 = r+d+j+1+m by omega]
      simp only [mul_pow,← pow_mul]
      rw [pow_add (r+d+j+1+m) ((2*c+2)*j) d]
      ring

/-- Spine mark identities and bounded unpaid omissions are already in
the finite code. The input price is on a fixed, decoded support;
no conditional positive-book probability occurs in this theorem. -/
theorem signed_numeric_paid_stratum
    {H : Type*} {X : H → Type*} [∀ h, MeasurableSpace (X h)]
    (prefixes : OutcomeLaw H) (clock : (h : H) → Measure (X h))
    (hFinite : ∀ h, IsFiniteMeasure (clock h))
    (n r d j c J M : ℕ) (A : (h : H) → Set (X h))
    (covered : (Σ m : Fin M, PaidNumericCode n r m.val d j c J) → (h : H) → Set (X h))
    (ok : (Σ m : Fin M, PaidNumericCode n r m.val d j c J) → H → Bool)
    {p α π β : ℝ} (hp : 0 ≤ p) (hα : 0 ≤ α) (hπ : 0 ≤ π) (hβ : 0 ≤ β)
    (hCover : ∀ h ∈ prefixes.outcomes, ∀ x ∈ A h, ∃ u, x ∈ covered u h)
    (hSupport : ∀ u h, ∀ x ∈ covered u h, ok u h = true)
    (hSpread : ∀ u, prob prefixes (ok u) ≤ π*p^(r+j+2*(u.1.val+d)))
    (hBound : ∀ u h, h ∈ prefixes.outcomes → ok u h = true →
      (clock h (covered u h)).toReal ≤ β * α^u.1.val/(u.1.val.factorial : ℝ)) :
    let E := (2*c+2)*j+d
    let R : ℝ := (r+d+j+1 : ℕ)
    let N : ℝ := (27^3*n*J : ℕ)
    mixedClockMass prefixes clock A ≤
      (π*β*p^(r+j)*(N*p^2)^d*((27^c)^j * 2^((2*c+2)*j) : ℕ)) *
      (R^E*(E.factorial : ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α))) := by
  classical
  dsimp only
  let E := (2*c+2)*j+d
  let R : ℝ := (r+d+j+1 : ℕ)
  let N : ℝ := (27^3*n*J : ℕ)
  let C : ℝ := ((27^c)^j * 2^((2*c+2)*j) : ℕ)
  let L : ℝ := π*β*p^(r+j)*(N*p^2)^d*C
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast (by omega : 1 ≤ r+d+j+1)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  change mixedClockMass prefixes clock A ≤
    L * (R^E*(E.factorial : ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α)))
  have hSum := mixed_clock_cover prefixes clock hFinite A covered ok
    (fun u => β * α^u.1.val/(u.1.val.factorial : ℝ)) hCover hSupport hBound
  refine hSum.trans ?_
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ m : Fin M, L * ((R+(m.val:ℝ))^E*(N*p^2*α)^m.val/(m.val.factorial : ℝ)) := by
      refine Finset.sum_le_sum fun m _ => ?_
      calc
        _ ≤ ∑ _u : PaidNumericCode n r m.val d j c J,
            (π*p^(r+j+2*(m.val+d)))*(β*α^m.val/(m.val.factorial : ℝ)) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hSpread ⟨m,u⟩) (by positivity)
        _ = (Fintype.card (PaidNumericCode n r m.val d j c J) : ℝ) *
            ((π*p^(r+j+2*(m.val+d)))*(β*α^m.val/(m.val.factorial : ℝ))) := by simp
        _ ≤ (N^(m.val+d)*C*(R+(m.val:ℝ))^E) *
            ((π*p^(r+j+2*(m.val+d)))*(β*α^m.val/(m.val.factorial : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h : (Fintype.card (PaidNumericCode n r m.val d j c J) : ℝ) ≤
              (((27^3*n*J)^(m.val+d) * (27^c)^j * 2^((2*c+2)*j) *
                (r+d+j+1+m.val)^((2*c+2)*j+d) : ℕ) : ℝ) := by
            exact_mod_cast paid_numeric_code_card n r m.val d j c J
          dsimp [N,C,R,E]
          push_cast at h ⊢
          simpa only [mul_assoc] using h
        _ = _ := by
          dsimp [L]
          rw [show r+j+2*(m.val+d)=r+j+2*m.val+2*d by ring]
          rw [pow_add N,pow_add p (r+j+2*m.val),pow_add p (r+j),pow_mul p 2 m.val,
            pow_mul p 2 d,mul_pow,mul_pow,mul_pow]
          ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hL
      rw [Fin.sum_univ_eq_sum_range (fun m : ℕ =>
        (R+(m:ℝ))^E*(N*p^2*α)^m/(m.factorial : ℝ))]
      exact polynomial_exponential_envelope hR (by positivity) E M

end
end JSP960.TrueFourCycle

