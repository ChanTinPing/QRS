module

public import TrueFourCycleIndependentOffShortCompatiblePortPositiveMass
public import TrueFourCycleIndependentOffShortCleanRelaxedOriginalInverse
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Extract the first actual third-label rejection from the concrete
backward arm. The entire physical path remains available for later
prefix/suffix incidence counting. -/
theorem off_short_first_actual_bad_label
    {G : Graph} {T : Finset Offer} (s : OffFreshBackwardState G)
    (B : List (OffFreshBackwardMove G T))
    (hBad : ∃ i<B.length,offFreshActualBadLabelAt s B i) :
    ∃ j<B.length,offFreshActualBadLabelAt s B j ∧
      ∀ i<j,¬offFreshActualBadLabelAt s B i := by
  let P (i : ℕ) := i<B.length ∧ offFreshActualBadLabelAt s B i
  have hex : ∃ i,P i := hBad
  let j := Nat.find hex
  obtain ⟨hLen,hJ⟩ := Nat.find_spec hex
  refine ⟨j,hLen,hJ,?_⟩
  intro i hi hI
  exact (Nat.find_min hex hi) ⟨hi.trans hLen,hI⟩


/-- Genuine first-rejection fibres are disjoint and cover the rejected
actual backward roster. No path with two bad positions is double paid. -/
theorem off_short_true_first_reject_fibres
    {G : Graph} {T : Finset Offer} (s : OffFreshBackwardState G)
    (A : Finset (List (OffFreshBackwardMove G T))) (k : ℕ)
    (hLen : ∀ B∈A,B.length=k) (w : List (OffFreshBackwardMove G T)→ℝ)
    (hA : ∀ B∈A,∃ i<B.length,offFreshActualBadLabelAt s B i) :
    (∑ B∈A,w B) =
    ∑ j∈range k,∑ B∈A.filter (fun B=>offFreshActualBadLabelAt s B j ∧
      ∀ i<j,¬offFreshActualBadLabelAt s B i),w B := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B hB
  obtain ⟨j,hj,hBad,hFirst⟩ := off_short_first_actual_bad_label s B (hA B hB)
  have hJ : j∈range k := Finset.mem_range.mpr (hLen B hB ▸ hj)
  symm
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left ⟨hBad,hFirst⟩]
  · intro i _ hne
    apply ite_eq_right
    rintro ⟨hi,hMin⟩
    rcases lt_or_gt_of_ne hne with h|h
    · exact hFirst i h hi
    · exact hMin j h hBad
  · exact fun hi=>(hi hJ).elim

end
end JSP960.TrueFourCycle
