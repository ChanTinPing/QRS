module

public import BookPrivateCavityPairCalibration
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.Eager
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable local instance : DecidableEq Offer := Classical.decEq _

/-- Take a single term in the exponential series at x=n. This avoids
the artificial quadratic depth paid by using only half the factorial. -/
theorem factorial_power_lower (n : ℕ) : ((n:ℝ)/Real.exp 1)^n ≤ (n.factorial:ℝ) := by
  have hf : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hE := Real.pow_div_factorial_le_exp (n:ℝ) (show (0:ℝ) ≤ n by positivity) n
  have hExp : Real.exp (n:ℝ) = (Real.exp 1)^n := by
    rw [show (n:ℝ) = (n:ℝ)*1 by ring,Real.exp_natCast_mul]
  have h := (div_le_iff₀ hf).mp hE
  rw [hExp] at h
  rw [div_pow]
  apply (div_le_iff₀ (show 0 < (Real.exp 1)^n by positivity)).mpr
  simpa only [mul_comm] using h

theorem factorial_linear_tail (ρ : ℝ) (n : ℕ) (hρ : 0 ≤ ρ)
    (hn : 2*Real.exp 1*ρ ≤ n) :
    ρ^n / ((n+1).factorial:ℝ) ≤ (1/2:ℝ)^n := by
  have hf : 0 < ((n+1).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply (div_le_iff₀ hf).mpr
  have h := pow_le_pow_left₀ hρ (show ρ ≤ (1/2:ℝ)*((n:ℝ)/Real.exp 1) by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith) n
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((factorial_power_lower n).trans (by exact_mod_cast Nat.factorial_le (Nat.le_succ n)))
    (by positivity))

theorem depthEnvelope_linear (B : ℝ) (n : ℕ) (hB : 0 ≤ B) (hn : 4*Real.exp 1*B ≤ n) :
    depthEnvelope B n ≤ (1/2:ℝ)^n := by
  unfold depthEnvelope
  exact factorial_linear_tail (2*B) n (by positivity) (by linarith)

variable {Root : Type*} [Fintype Root] [DecidableEq Root] {g : Graph} {os : List Offer} {L : ℕ}

theorem canonical_private_book_calibrated_linear
    (hw : ∀ a ∈ os.toFinset, Eligible g a) (tags : List Root)
    (e : Root → CutEdge g) (n : ℕ) (hn : n = 0 ∨ n-1 ≤ L)
    {D r δ B P : ℝ} (hD : 0 < D) (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hE : ∀ s ∈ Icc 0 (normalizedFinalTime D),
      ‖NormedSpace.exp ((-s) • ((physicalCatalog g os.toFinset hw).toPrivateIncidence
        (cutCatalog_incidence _ _ _)).transition D)‖ ≤ P)
    (hCount : ∀ e, (((physicalCatalog g os.toFinset hw).offers e).card : ℝ)/D ≤ B)
    (hForce : ∀ e, |1 - (((physicalCatalog g os.toFinset hw).offers e).card : ℝ)/D| ≤ δ)
    (hmin : ∀ e, 2 ≤ ((physicalCatalog g os.toFinset hw).offers e).card)
    (hSmall : P * normalizedFinalTime D *
        (δ + B * (3 * (8 * normalizedFinalTime D / D) + 400 * r^2)) +
        8 * normalizedFinalTime D / D < r)
    (hDepth : 4*Real.exp 1*(B*D) ≤ n)
    {ε : ℝ}
    (hε : 2*r*benchmark D 1 + B*D*(1/2:ℝ)^n ≤ ε*benchmark D 1)
    (hε1 : ε ≤ 1) :
    let J := tags.toFinset
    let mass := ((Measure.pi (fun _ : Address Root g os L => clockMeasure))
      {get | ((book (fun o => catalog (nextCall o)) n
        (rootInput tags (fun tag => {e tag}) (1:ℝ))).run get).2 = true}).toReal
    (1 - ε)^J.card ≤ mass / benchmark D 1 ^ J.card ∧
      mass / benchmark D 1 ^ J.card ≤ (1 + ε)^J.card := by
  apply canonical_private_book_calibrated hw tags e n hn hD hr0 hr hδ hB hP hE hCount hForce hmin hSmall _ hε1
  exact (add_le_add_right (mul_le_mul_of_nonneg_left
    (depthEnvelope_linear (B*D) n (by positivity) hDepth) (by positivity)) _).trans hε

end JSP960.BookPrivateCavity

