module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldOrderedTerminals
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- The terminal deleted slot of an actual atlas arm is exactly
its exposing non-anchor endpoint. This also handles empty arms:
the right deleted slot is then its actual first exit, not a birth. -/
theorem off_short_old_actual_atlas_last_other
    (C : DegreeGateCoverChart) (s f : Edge) (W : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W f) (x : ℕ)
    (hx : x∈({s.1,s.2}:Finset ℕ))
    (hStay : ∀ z∈W,x∈({z.2.1,z.2.2}:Finset ℕ)) :
    (offShortFormalOther x s::W.map (fun p=>p.1.c)).getLast?=
      some (offShortFormalOther x f) := by
  rw [←off_short_old_atlas_rim_is_top_list C s f W hW x hx hStay]
  induction hW with
  | empty => rfl
  | step hR hChild hTail ih =>
    rename_i t g f W
    have hNext := hStay _ List.mem_cons_self
    have hLater : ∀ q∈W,x∈({q.2.1,q.2.2}:Finset ℕ) :=
      fun q h=>hStay q (List.mem_cons_of_mem _ h)
    simpa only [List.map_cons,List.getLast?_cons_cons] using ih hNext hLater

/-- The same chronological walk after painting preserves the exact
endpoint convention used by both existing live wheel constructors. -/
theorem off_short_old_actual_atlas_last_painted
    (C : DegreeGateCoverChart) (s f : Edge) (W : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W f) (x : ℕ)
    (hx : x∈({s.1,s.2}:Finset ℕ))
    (hStay : ∀ z∈W,x∈({z.2.1,z.2.2}:Finset ℕ)) :
    ((offShortFormalOther x s::W.map (fun p=>p.1.c)).map C.φ).getLast?=
      some (C.φ (offShortFormalOther x f)) := by
  rw [List.getLast?_map,off_short_old_actual_atlas_last_other C s f W hW x hx hStay]
  rfl

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
