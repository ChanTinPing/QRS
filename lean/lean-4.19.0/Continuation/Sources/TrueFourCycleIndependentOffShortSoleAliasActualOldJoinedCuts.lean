module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldRimTops
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Right positive: the literal merger removes the latest right
slot, before removing the inherited start for a common exit. -/
theorem off_short_old_joined_rim_right_snoc
    (A V : List ℕ) (t c : ℕ) :
    offShortAliasJoinedRim A ((t::V)++[c])=(A++V.reverse)++[t] := by
  simp [offShortAliasJoinedRim,List.reverse_append,List.append_assoc]

theorem off_short_old_joined_rim_right_empty
    (A : List ℕ) (t : ℕ) :
    offShortAliasJoinedRim A [t]=A := by
  simp [offShortAliasJoinedRim]

theorem off_short_old_joined_rim_shared_right_snoc
    (A V : List ℕ) (s c : ℕ) :
    (offShortAliasJoinedRim A ((s::V)++[c])).dropLast=A++V.reverse := by
  rw [off_short_old_joined_rim_right_snoc]
  simp

theorem off_short_old_joined_rim_shared_left_snoc
    (A : List ℕ) (s b : ℕ) :
    (offShortAliasJoinedRim (A++[b]) [s]).dropLast=A := by
  rw [off_short_old_joined_rim_right_empty]
  simp

theorem off_short_old_joined_rim_map
    (φ : ℕ→ℕ) (L R : List ℕ) :
    offShortAliasJoinedRim (L.map φ) (R.map φ)=(offShortAliasJoinedRim L R).map φ := by
  simp only [offShortAliasJoinedRim,List.map_append,List.map_reverse,List.map_drop]

/-- Common-exit native word with positive right arm. This applies
also to left-empty return (L=[]), using the inherited s once. -/
theorem off_short_actual_old_joined_rim_shared_nodup
    (U : Finset ℕ) (φ : ℕ→ℕ) (s b c : ℕ) (L V : List ℕ)
    (hb : b∈U) (hc : c∈U) (hne : b≠c) (hMeet : φ b=φ c)
    (hDefect : U.card-(U.image φ).card=1)
    (hL : L.Nodup) (hV : V.Nodup) (hsL : s∉L) (hsV : s∉V)
    (hDisj : ∀ i∈L,∀ j∈V,i≠j)
    (hU : ∀ i∈(s::L)++V.reverse,i∈U)
    (hCL : c∉s::L) (hCV : c∉V) :
    (offShortAliasJoinedRim ((s::L).map φ) (((s::V)++[c]).map φ)).dropLast.Nodup := by
  rw [off_short_old_joined_rim_map,←List.map_dropLast,
    off_short_old_joined_rim_shared_right_snoc]
  exact off_short_old_shared_positive_formal_rim U φ s b c L V hb hc hne hMeet
    hDefect hL hV hsL hsV hDisj hU hCL hCV

/-- Common-exit native word with empty right arm. Drop the
nonempty left terminal, not s. -/
theorem off_short_actual_old_joined_rim_right_empty_nodup
    (U : Finset ℕ) (φ : ℕ→ℕ) (s c : ℕ) (L : List ℕ)
    (hs : s∈U) (hc : c∈U) (hsc : s≠c) (hMeet : φ s=φ c)
    (hDefect : U.card-(U.image φ).card=1)
    (hL : L.Nodup) (hsL : s∉L) (hcL : c∉L)
    (hU : ∀ i∈s::L,i∈U) :
    (offShortAliasJoinedRim (((s::L)++[c]).map φ) ([s].map φ)).dropLast.Nodup := by
  rw [off_short_old_joined_rim_map,←List.map_dropLast,
    off_short_old_joined_rim_shared_left_snoc]
  exact off_short_old_shared_empty_formal_rim U φ s c L hs hc hsc hMeet hDefect
    hL hsL hcL hU

/-- Distinct exits, including an empty left arm. Use the full
formal support with the right terminal erased before painting. -/
theorem off_short_actual_old_joined_rim_distinct_nodup
    (U : Finset ℕ) (φ : ℕ→ℕ) (b c t : ℕ) (A V : List ℕ)
    (hb : b∈U) (hc : c∈U) (hne : b≠c) (hMeet : φ b=φ c)
    (hDefect : U.card-(U.image φ).card=1)
    (hFormal : ((A++V.reverse)++[t]).Nodup)
    (hU : ∀ i∈(A++V.reverse)++[t],i∈U)
    (hC : c∉(A++V.reverse)++[t]) :
    (offShortAliasJoinedRim (A.map φ) (((t::V)++[c]).map φ)).Nodup := by
  rw [off_short_old_joined_rim_map,off_short_old_joined_rim_right_snoc]
  exact off_short_sole_alias_rim_paint_nodup U φ b c hb hc hne hMeet hDefect
    _ hFormal hU hC

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
