module

public import TrueFourCycleNativeRetainedRows
public import TrueFourCycleNativeRowRemovedFactor
@[expose] public section

/-! The retained row can exclude at most one different candidate per
terminal marked word. All later tests after departure use the original
private catalogue. A bounded number of marked ancestry endpoints thus
gives a bounded, explicit row payment (uniform in total path length). -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PreparedCalibration
open Set
open scoped List ENNReal BigOperators
noncomputable section
variable {R : Type*} {g : Graph} {os : List Offer} {B : ℕ}
local instance : DecidableEq (Address R g os B) := Classical.decEq _

theorem retained_side_row_omission_card
    {J : Type*} [Fintype J]
    (c : Call R g os B) (terminal : J→List (OfferType os)) :
    ((catalog c).toFinset \ (retainedSideCatalog (range terminal) c).toFinset).card≤Fintype.card J := by
  classical
  apply (Finset.card_le_card_of_injOn
    (fun a : Address R g os B=>a.2)
    (t:=continuingGateOffers c terminal) ?_ ?_).trans (continuingGateOffers_card_le c terminal)
  · intro a ha
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp ha
    have ha' := List.mem_toFinset.mp ha
    have hn' : ¬a∈retainedSideCatalog (range terminal) c := fun h=>hn (List.mem_toFinset.mpr h)
    unfold retainedSideCatalog at hn'
    rw [List.mem_filter] at hn'
    have hQ : ¬∀ v∈range terminal,¬callStem c++[a.2]<+:v := by
      intro h
      exact hn' ⟨ha',decide_eq_true h⟩
    push_neg at hQ
    obtain ⟨v,⟨j,hj⟩,hV⟩ := hQ
    have hJ : ∃ j,callStem c++[a.2]<+:terminal j := ⟨j,hj.symm ▸ hV⟩
    simpa only [continuingGateOffers,Finset.mem_filter,Finset.mem_univ,true_and] using hJ
  · intro a ha b hb he
    have ha' := (catalog_mem.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1)).1
    have hb' := (catalog_mem.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hb).1)).1
    exact Prod.ext (ha'.trans hb'.symm) he

theorem retained_side_row_mass_with_marked_word_budget
    [Fintype R] {J : Type*} [Fintype J]
    (c : Call R g os B) (terminal : J→List (OfferType os))
    (j : ℕ) (hCap : c.history.back.length+j≤B) (s : ℝ) (w : ℝ≥0∞) (hw : w≤1)
    (hW : ∀ a∈(catalog c).toFinset \ (retainedSideCatalog (range terminal) c).toFinset,
      w≤failMass a j s) :
    w^(Fintype.card J)*firstRowPassMass c (retainedSideCatalog (range terminal) c) j s≤callMass c (j+1) s := by
  have h := retained_side_row_omission_card c terminal
  have hp := first_row_pass_mass_pays_omitted_factors c _ (retainedSideCatalog_subset _ _) j hCap s w hW
  exact (mul_le_mul_right' (pow_le_pow_of_le_one (zero_le w) hw h) _).trans hp

end
end JSP960.TrueFourCycle

