module

public import BookPrivateCavityRoots
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.Eager
open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable local instance : DecidableEq Offer := Classical.decEq _

variable {Root : Type*} [Fintype Root] [DecidableEq Root] {g : Graph} {os : List Offer} {L : ℕ}

theorem canonical_private_book_calibrated
    (hw : ∀ a ∈ os.toFinset, Eligible g a) (tags : List Root)
    (e : Root → CutEdge g) (n : ℕ) (hn : n = 0 ∨ n - 1 ≤ L)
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

    {ε : ℝ}
    (hε : 2 * r * benchmark D 1 + (B * D) *
      ((2 * (B * D))^n / (Nat.factorial (n+1) : ℝ)) ≤ ε * benchmark D 1)
    (hε1 : ε ≤ 1) :
    let J := tags.toFinset
    let mass := ((Measure.pi (fun _ : Address Root g os L => clockMeasure))
      {get | ((book (fun o => catalog (nextCall o)) n
        (rootInput tags (fun tag => {e tag}) (1:ℝ))).run get).2 = true}).toReal
    (1 - ε)^J.card ≤ mass / benchmark D 1 ^ J.card ∧
      mass / benchmark D 1 ^ J.card ≤ (1 + ε)^J.card := by
  classical
  let J := tags.toFinset
  let C := physicalCatalog g os.toFinset hw
  let Q := benchmark D 1
  have hQ : 0 < Q := benchmark_pos hD.le (by norm_num)
  let q (tag : Root) := ((Measure.pi (fun _ : Address Root g os L => clockMeasure))
    (rootPass (rootCall tag {e tag}) n 1)).toReal
  have hbound (tag : Root) : |q tag - Q| ≤ ε * Q := by
    have hh := canonical_private_root_calibrated (L := L) hw tag (e tag) n hn
      hD hr0 hr hδ hB hP hE hCount hForce hmin hSmall
    change |q tag - Q| ≤ _ at hh
    have hcnt : ((C.offers (e tag)).card : ℝ) ≤ B * D :=
      (div_le_iff₀ hD).mp (hCount (e tag))
    exact hh.trans ((add_le_add_right (mul_le_mul_of_nonneg_right hcnt (by positivity)) _).trans hε)
  have hratio (tag : Root) : 1 - ε ≤ q tag / Q ∧ q tag / Q ≤ 1 + ε := by
    have h := abs_le.mp (hbound tag)
    exact ⟨(le_div_iff₀ hQ).mpr (by nlinarith [h.1]),
      (div_le_iff₀ hQ).mpr (by nlinarith [h.2])⟩
  change _ ≤ ((_ : ℝ≥0∞).toReal) / Q ^ J.card ∧ _ ≤ _
  rw [canonical_private_book_product clockMeasure tags (fun tag => {e tag}) n 1, ENNReal.toReal_prod]
  change (1 - ε)^J.card ≤ (∏ tag ∈ J, q tag) / Q ^ J.card ∧
    (∏ tag ∈ J, q tag) / Q ^ J.card ≤ (1+ε)^J.card
  rw [← Finset.prod_const (s := J) Q, ← Finset.prod_div_distrib]
  constructor
  · rw [← Finset.prod_const (s := J) (1 - ε)]
    exact Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun tag _ => (hratio tag).1)
  · rw [← Finset.prod_const (s := J) (1 + ε)]
    exact Finset.prod_le_prod₀ (fun _ _ => div_nonneg ENNReal.toReal_nonneg hQ.le)
      (fun tag _ => (hratio tag).2)

end JSP960.BookPrivateCavity

