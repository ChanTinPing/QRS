module

public import TrueFourCycleIndependentOffShortSoleAliasFixedWheelLabelBank
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical
noncomputable section

/-- Literal role arrays before encoding: different exits keep the
entire joined rim (σ supplies its final closing edge). Shared
exits remove the repeated last slot and keep σ's extra corner
instead. Both use exactly a+b+2 labels. -/
def offShortAliasWheelLabelLine (x z s t : ℕ) (L R : List ℕ) : List ℕ :=
  let J := offShortAliasJoinedRim (s::L) (t::R)
  if s=t then x::z::J.dropLast else x::J

theorem off_short_alias_wheel_label_line_length
    (x z s t : ℕ) (L R : List ℕ) :
    (offShortAliasWheelLabelLine x z s t L R).length=L.length+R.length+2 := by
  have hj : (offShortAliasJoinedRim (s::L) (t::R)).length=L.length+R.length+1 := by
    simp [offShortAliasJoinedRim,List.length_cons,List.length_drop]
  unfold offShortAliasWheelLabelLine
  dsimp only
  split
  · simp only [List.length_cons,List.length_dropLast,hj]; omega
  · simp only [List.length_cons,hj]

/-- In the common-exit case the appended closing label is fixed by
the recorded start, so removing it cannot identify two labels lines.
The extra σ corner is recovered from the line itself. -/
theorem off_short_alias_compact_shared_exit_decode
    (x s z z' : ℕ) (L R L' R' : List ℕ)
    (hClose : (offShortAliasJoinedRim (s::L) (s::R)).dropLast++[s]=
      offShortAliasJoinedRim (s::L) (s::R))
    (hClose' : (offShortAliasJoinedRim (s::L') (s::R')).dropLast++[s]=
      offShortAliasJoinedRim (s::L') (s::R'))
    (h : offShortAliasWheelLabelLine x z s s L R=offShortAliasWheelLabelLine x z' s s L' R') :
    z=z' ∧ offShortAliasJoinedRim (s::L) (s::R)=offShortAliasJoinedRim (s::L') (s::R') := by
  simp only [offShortAliasWheelLabelLine,if_pos rfl,if_true,List.cons.injEq,true_and] at h
  exact ⟨h.1,hClose.symm.trans ((congrArg (fun q=>q++[s]) h.2).trans hClose')⟩

end
end JSP960.TrueFourCycle
