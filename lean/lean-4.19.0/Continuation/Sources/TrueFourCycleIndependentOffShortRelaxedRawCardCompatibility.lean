module

public import TrueFourCycleIndependentOffShortTableRawCard
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Compatibility of a relaxed actual port on the reverse incidence
roster. This test uses only physical labels and exact local lengths.
In particular, it does not consult a totalization fallback. -/
theorem off_short_raw_graft_card_zero_iff
    {G : Graph} {T : Finset Offer} (e : CutEdge G) (P W V : DegreeGateWord)
    (B : List (OffFreshBackwardMove G T)) (s : OffFreshBackwardState G)
    (hLen : B.length=P.length)
    (hLoc : s.2=offNativePairFootprint (degreeGateWordEnd e.val P) W V)
    (hCap : s.2.card≤2+W.length+(V.length-1))
    (hRead : offNativePairFootprint e.val (P++W) (P++V)=
      s.2∪(offNativeBackwardNewLabels s B).toFinset) :
    (offNativePairFootprint e.val (P++W) (P++V)).card =
      2+(P++W).length+((P++V).length-(P.length+1)) ↔
    (offNativePairFootprint (degreeGateWordEnd e.val P) W V).card =
      2+W.length+(V.length-1) ∧ ∀ i,¬offFreshActualBadLabelAt s B i := by
  letI : DecidableEq ℕ := Classical.decEq _
  have hRead' : offNativePairFootprint e.val (P++W) (P++V)=
      s.2∪(offNativeBackwardNewLabels s B).toFinset := by
    rw [hRead]
    ext z
    simp only [Finset.mem_union,List.mem_toFinset]
  have hAdd := off_birth_repeats_exact (offNativeBackwardNewLabels s B) s.2
  rw [off_native_backward_new_label_length B s,hLen,←hRead'] at hAdd
  rw [←hLoc,←off_native_backward_zero_repeats_iff]
  simp only [List.length_append]
  omega

end
end JSP960.TrueFourCycle
