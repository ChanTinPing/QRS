module

public import TrueFourCycleNonincidentLiteralOffRank
public import TrueFourCycleNonincidentRareRankInvariant
public import TrueFourCycleNativeTerminalFourJobs
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookPrivateCavity
open JSP960.BookJointSurvival MeasureTheory
open scoped ENNReal Classical
noncomputable section

def nativeBoolToFin2 {os : List Offer} : (OfferType os×Bool) ≃ (OfferType os×Fin 2) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.symm (finTwoEquiv : Fin 2≃Bool))

theorem nativeFin2Tape_eq_rank_coordinate {os : List Offer} (x : OfferType os×Bool→ℝ) :
    nativeFin2Tape x=x∘nativeBoolToFin2.symm := by
  funext a
  obtain ⟨t,j⟩ := a
  fin_cases j <;> rfl

/-- The overflow event on the actual paced OFF-pivot tape is dominated by
the full IID clock overflow event times exactly the number of physical
replica coordinates. -/
theorem native_off_overflow_rank_cost
    {Root : Type*} {g : Graph} {os : List Offer}
    {B D n : ℕ} {e f : Edge} {seen : Finset ℕ} {d eta : ℝ}
    (C : ActualFourOverflowHost Root g os B D n e f seen d eta)
    (hC : C.t=2) (pivot : OfferType os) :
    PriorityClockLaw.clockMeasure clockMeasure
      {x : ClockWithout (pivot,false)→ℝ |
        actualFourOverflow C (nativeFin2Tape (fillOffClock (pivot,false) 1 x))} ≤
      (Fintype.card (OfferType os×Bool):ℝ≥0∞)*
        PriorityClockLaw.clockMeasure clockMeasure
          {r : OfferType os×Bool→ℝ | actualFourOverflow C (nativeFin2Tape r)} := by
  let Bad : Set (OfferType os×Bool→ℝ) := {r | actualFourOverflow C (nativeFin2Tape r)}
  have hInv : ∀ (l : ℕ) (q : Fin l≃(OfferType os×Bool)) x y,
      x∈PriorityClockLaw.chamber q → y∈PriorityClockLaw.chamber q →
      (∀ a,x a≤1) → (∀ a,y a≤1) → x∈Bad → y∈Bad := by
    intro l q x y hx hy hX hY h
    let q' := q.trans (nativeBoolToFin2 (os:=os))
    have hx' : nativeFin2Tape x∈PriorityClockLaw.chamber q' := by
      simpa [nativeFin2Tape_eq_rank_coordinate,PriorityClockLaw.chamber,q',Function.comp_def] using hx
    have hy' : nativeFin2Tape y∈PriorityClockLaw.chamber q' := by
      simpa [nativeFin2Tape_eq_rank_coordinate,PriorityClockLaw.chamber,q',Function.comp_def] using hy
    exact (real_four_overflow_same_chamber C hC q' _ _ hx' hy'
      (by simpa [nativeFin2Tape_eq_rank_coordinate,Function.comp_def] using
        fun a=>hX ((nativeBoolToFin2 (os:=os)).symm a))
      (by simpa [nativeFin2Tape_eq_rank_coordinate,Function.comp_def] using
        fun a=>hY ((nativeBoolToFin2 (os:=os)).symm a))).mp h
  have hBound := literal_off_one_rare_mass (pivot,false) Bad hInv
  convert hBound using 1
  congr 2
  exact Subsingleton.elim _ _

end
end JSP960.TrueFourCycle
