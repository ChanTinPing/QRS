module

public import TrueFourCycleIndependentOffShortNativeRawFibreEquiv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- The original cut is recovered from the check at the first
local post-fork candidate. Only the candidate type (not its
chosen child) is compared at the last shared birth. -/
theorem off_short_exact_cut_iff_local_break (D : OffShortRawParts) :
    (∀ i,DegreeGateSharedIndex D.leftWord D.rightWord i ↔ i < D.earlier.length + 1) ↔
      ¬DegreeGateSharedIndex ((D.terminal,D.leftStart)::D.left)
        ((D.terminal,D.rightStart)::D.right) 1 := by
  rw [←off_short_true_cut_local]
  constructor
  · intro h hBad
    exact (Nat.lt_irrefl _) ((h _).mp hBad)
  · intro hBreak i
    constructor
    · intro h
      by_contra hNot
      have hle : D.earlier.length + 1 ≤ i := Nat.le_of_not_gt hNot
      rcases lt_or_eq_of_le hle with hi|hi
      · exact hBreak (degree_gate_shared_index_mono D.leftWord D.rightWord _ _ hi h)
      · exact hBreak (hi ▸ h)
    · intro hi
      have hShared := off_short_raw_parts_shared D
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi'|hi'
      · exact degree_gate_shared_index_mono D.leftWord D.rightWord _ _ hi' hShared
      · exact hi'.symm ▸ hShared

/-- Two local re-rooted mark admissions glue to the exact original
pair with one shared type and the correct missing predecessor. -/
theorem off_short_exact_pair_admission_iff
    (T : Finset Offer) (e : Edge) (d : ℕ) (t : Offer) (D : OffShortRawParts) :
    (DegreeGateWordOfferOK T e d D.leftWord t ∧ DegreeGateWordOfferOK T e d D.rightWord t ∧
      ∀ i,DegreeGateSharedIndex D.leftWord D.rightWord i ↔ i < D.earlier.length + 1) ↔
    (degreeGateAllowedWord T e none D.earlier ∧
      some D.terminal≠degreeGateWordLast none D.earlier ∧
      DegreeGateWordOfferOK T (degreeGateWordEnd e D.earlier) (d-D.earlier.length)
        ((D.terminal,D.leftStart)::D.left) t ∧
      DegreeGateWordOfferOK T (degreeGateWordEnd e D.earlier) (d-D.earlier.length)
        ((D.terminal,D.rightStart)::D.right) t ∧
      ¬DegreeGateSharedIndex ((D.terminal,D.leftStart)::D.left)
        ((D.terminal,D.rightStart)::D.right) 1) := by
  rw [off_short_exact_cut_iff_local_break D]
  unfold OffShortRawParts.leftWord OffShortRawParts.rightWord
  simp only [List.append_assoc,List.singleton_append,off_short_reroot_mark_word_exact]
  tauto

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
