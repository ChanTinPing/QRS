module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldSharedPacked
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Different exits with the right arm empty. Its terminal is
its start c, which is absent from the literal left formal line,
even though its paint is the final physical slot of that line. -/
theorem off_short_old_actual_distinct_empty_right_nodup
    (U : Finset ℕ) (C : DegreeGateCoverChart) (s t e : Edge)
    (W : List (Offer×Edge)) (hw : OffShortAtlasArm C s W e)
    (x b : ℕ) (hTop : s.2=t.2) (hs : s.1≤s.2) (ht : t.1≤t.2)
    (hInit : offShortFormalOther x s≠offShortFormalOther x t)
    (hb : b∈U) (hc : offShortFormalOther x t∈U)
    (hbc : b≠offShortFormalOther x t) (hMeet : C.φ b=C.φ (offShortFormalOther x t))
    (hDefect : U.card-(U.image C.φ).card=1)
    (hU : ∀ i∈offShortFormalOther x s::W.map (fun z=>z.1.c),i∈U) :
    (offShortAliasJoinedRim ((offShortFormalOther x s::W.map (fun z=>z.1.c)).map C.φ)
      ([offShortFormalOther x t].map C.φ)).Nodup := by
  rw [off_short_old_joined_rim_map,off_short_old_joined_rim_right_empty]
  have hp := off_short_old_atlas_no_start_top C s s e W hw rfl hs x
  have hq := off_short_old_atlas_no_start_top C s t e W hw hTop.symm ht x
  exact off_short_sole_alias_rim_paint_nodup U C.φ b (offShortFormalOther x t) hb hc hbc hMeet
    hDefect _ (List.nodup_cons.mpr ⟨hp,(off_short_actual_atlas_arm_tops C s e W hw).1⟩) hU
    (by simp [hInit.symm,hq])

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
