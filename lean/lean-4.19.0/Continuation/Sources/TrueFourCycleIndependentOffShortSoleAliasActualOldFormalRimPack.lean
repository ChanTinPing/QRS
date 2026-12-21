module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldDecodeMeeting
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

private theorem off_short_old_nodup_append (L R : List ℕ)
    (hL : L.Nodup) (hR : R.Nodup)
    (hD : ∀ i∈L,∀ j∈R,i≠j) : (L++R).Nodup := by
  exact List.pairwise_append.mpr ⟨hL,hR,hD⟩

/-- Different starts: retain the left terminal and erase the right
terminal, even when the right terminal is its inherited start.
The input to the full-defect lemma is the actual formal joined line. -/
theorem off_short_old_distinct_formal_rim
    (U : Finset ℕ) (φ : ℕ→ℕ) (s b c : ℕ) (L V : List ℕ)
    (hb : b∈U) (hc : c∈U) (hne : b≠c) (hMeet : φ b=φ c)
    (hDefect : U.card-(U.image φ).card=1)
    (hLeft : (s::L).Nodup) (hRight : V.Nodup)
    (hDisj : ∀ i∈s::L,∀ j∈V,i≠j)
    (hU : ∀ i∈(s::L)++V.reverse,i∈U)
    (hC : c∉(s::L)++V.reverse) :
    ((((s::L)++V.reverse).map φ)).Nodup := by
  apply off_short_sole_alias_rim_paint_nodup U φ b c hb hc hne hMeet hDefect _ ?_ hU hC
  apply off_short_old_nodup_append _ _ hLeft (List.nodup_reverse.mpr hRight)
  intro i hi j hj
  exact hDisj i hi j (List.mem_reverse.mp hj)

/-- Common start and two positive arms: erase the right terminal,
then omit the repeated inherited start on the right. Only the
genuine newborns of that arm remain in the appended list. -/
theorem off_short_old_shared_positive_formal_rim
    (U : Finset ℕ) (φ : ℕ→ℕ) (s b c : ℕ) (L V : List ℕ)
    (hb : b∈U) (hc : c∈U) (hne : b≠c) (hMeet : φ b=φ c)
    (hDefect : U.card-(U.image φ).card=1)
    (hL : L.Nodup) (hV : V.Nodup) (hsL : s∉L) (hsV : s∉V)
    (hDisj : ∀ i∈L,∀ j∈V,i≠j)
    (hU : ∀ i∈(s::L)++V.reverse,i∈U)
    (hCL : c∉s::L) (hCV : c∉V) :
    (((s::L)++V.reverse).map φ).Nodup := by
  apply off_short_old_distinct_formal_rim U φ s b c L V hb hc hne hMeet hDefect
    (List.nodup_cons.mpr ⟨hsL,hL⟩) hV ?_ hU ?_
  · intro i hi j hj
    rcases List.mem_cons.mp hi with rfl|hi
    · exact fun h=>hsV (h.symm ▸ hj)
    · exact hDisj i hi j hj
  · intro h
    rcases List.mem_append.mp h with h|h
    · exact hCL h
    · exact hCV (List.mem_reverse.mp h)

/-- Common start and exactly one positive arm. In the right-empty
case the final LEFT newborn must be erased; in the left-empty
case the right terminal is erased before reversing its interior.
The lemma takes the erased newborn as c, rather than fixing c
to the right branch regardless of which branch is empty. -/
theorem off_short_old_shared_empty_formal_rim
    (U : Finset ℕ) (φ : ℕ→ℕ) (s c : ℕ) (W : List ℕ)
    (hs : s∈U) (hc : c∈U) (hsc : s≠c) (hMeet : φ s=φ c)
    (hDefect : U.card-(U.image φ).card=1)
    (hW : W.Nodup) (hsW : s∉W) (hcW : c∉W)
    (hU : ∀ i∈s::W,i∈U) :
    ((s::W).map φ).Nodup := by
  apply off_short_sole_alias_rim_paint_nodup U φ s c hs hc hsc hMeet hDefect _
    (List.nodup_cons.mpr ⟨hsW,hW⟩) hU
  intro h
  rcases List.mem_cons.mp h with h|h
  · exact hsc h.symm
  · exact hcW h

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
