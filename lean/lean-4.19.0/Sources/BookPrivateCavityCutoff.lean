module

public import BookPrivateCavityBookLaw
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.Eager
open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable local instance : DecidableEq Offer := Classical.decEq _

variable {Root : Type*} [Fintype Root] [DecidableEq Root] {g : Graph} {os : List Offer} {L : ℕ}

/-- At even depth twice much larger than the squared branch rate, the
finite clock tree error is geometric rather than a potentially large power. -/
theorem factorial_even_tail (a : ℝ) (m : ℕ)
    (hm : 2*a^2 ≤ (m : ℝ)+1) :
    a ^ (2*m) / (Nat.factorial (2*m+1) : ℝ) ≤ (1/2 : ℝ) ^ m := by
  have hm0 : 0 < (m : ℝ)+1 := by positivity
  have h0 : 0 < (Nat.factorial (2*m+1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h1 : ((m : ℝ)+1)^m ≤ (Nat.factorial (2*m+1) : ℝ) := by
    have hnat : (m+1)^m ≤ Nat.factorial (2*m+1) := by
      have hp := Nat.factorial_mul_pow_le_factorial (m := m) (n := m)
      have hbase : 1 ≤ m.factorial := Nat.factorial_pos m
      calc
        _ = 1 * (m+1)^m := by simp
        _ ≤ m.factorial * (m+1)^m := Nat.mul_le_mul_right _ hbase
        _ ≤ (m+m).factorial := hp
        _ ≤ _ := Nat.factorial_le (by omega)
    exact_mod_cast hnat
  apply (div_le_iff₀ h0).mpr
  calc
    a ^ (2*m) = (a^2)^m := by rw [pow_mul]
    _ ≤ (((m : ℝ)+1)/2)^m := pow_le_pow_left₀ (sq_nonneg _) (by linarith) _
    _ = (1/2 : ℝ)^m * ((m : ℝ)+1)^m := by rw [← mul_pow]; congr 1; ring
    _ ≤ (1/2 : ℝ)^m * (Nat.factorial (2*m+1) : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)

theorem canonical_private_book_calibrated_even
    (hw : ∀ a ∈ os.toFinset, Eligible g a) (tags : List Root)
    (e : Root → CutEdge g) (m : ℕ) (hn : 2*m = 0 ∨ 2*m - 1 ≤ L)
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

    (hm : 2 * (2 * (B * D))^2 ≤ (m : ℝ) + 1)
    {ε : ℝ}
    (hε : 2 * r * benchmark D 1 + (B * D) *
      (1/2 : ℝ)^m ≤ ε * benchmark D 1)
    (hε1 : ε ≤ 1) :
    let J := tags.toFinset
    let mass := ((Measure.pi (fun _ : Address Root g os L => clockMeasure))
      {get | ((book (fun o => catalog (nextCall o)) (2*m)
        (rootInput tags (fun tag => {e tag}) (1:ℝ))).run get).2 = true}).toReal
    (1 - ε)^J.card ≤ mass / benchmark D 1 ^ J.card ∧
      mass / benchmark D 1 ^ J.card ≤ (1 + ε)^J.card := by
  apply canonical_private_book_calibrated hw tags e (2*m) hn hD hr0 hr hδ hB hP
    hE hCount hForce hmin hSmall _ hε1
  exact (add_le_add_right (mul_le_mul_of_nonneg_left
    (factorial_even_tail (2 * (B * D)) m hm) (mul_nonneg hB hD.le)) _).trans hε

end JSP960.BookPrivateCavity

