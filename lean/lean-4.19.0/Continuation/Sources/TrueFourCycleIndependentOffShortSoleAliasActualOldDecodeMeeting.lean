module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldCompactCases
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- At fixed ordered lengths, the physical meeting label is itself
read from the wheel: no free y coordinate is added to its code. -/
theorem off_short_actual_old_decode_meeting
    (s t : ℕ) (L R L' R' : List ℕ) (y y' : ℕ)
    (hLen : L.length=L'.length)
    (hY : (s::L).getLast?=some y) (hY' : (s::L').getLast?=some y')
    (h : offShortAliasJoinedRim (s::L) (t::R) =
      offShortAliasJoinedRim (s::L') (t::R')) : y=y' := by
  have h1 := congrArg (List.take (s::L).length) h
  have hLen' : (s::L).length=(s::L').length := by simp [hLen]
  unfold offShortAliasJoinedRim at h1
  rw [List.take_left,hLen',List.take_left] at h1
  have hy := congrArg List.getLast? h1
  rw [hY,hY'] at hy
  exact Option.some.inj hy

/-- Once compact arrays have decoded the ordered joined rim, the
only remaining label needed is the genuinely old third label.
Extra reversal factors must not be charged to the marker fibre. -/
theorem off_short_actual_old_ordered_fibre_reconstruction
    (x s t y y' z : ℕ) (L R L' R' : List ℕ) (W V W' V' : DegreeGateWord)
    (σ τ τ' : Offer) (sExit tExit : Edge) (P : DegreeGateWord) (e : Edge)
    (hL : L.length=L'.length)
    (hY : (s::L).getLast?=some y) (hY' : (s::L').getLast?=some y')
    (hR : (t::R).reverse.head?=some y) (hR' : (t::R').reverse.head?=some y')
    (hCode : offShortAliasJoinedRim (s::L) (t::R)=
      offShortAliasJoinedRim (s::L') (t::R'))
    (hWL : OffShortAliasRimTrace x s L W) (hWR : OffShortAliasRimTrace x t R V)
    (hWL' : OffShortAliasRimTrace x s L' W') (hWR' : OffShortAliasRimTrace x t R' V')
    (hτ : faceVerts τ={x,y,z}) (hτ' : faceVerts τ'={x,y',z}) :
    (e,(P++(σ,sExit)::W,P++(σ,tExit)::V),τ) =
    (e,(P++(σ,sExit)::W',P++(σ,tExit)::V'),τ') := by
  have hMeet := off_short_actual_old_decode_meeting s t L R L' R' y y'
    hL hY hY' hCode
  subst y'
  exact off_short_actual_old_wheel_label_reconstructs_marks x s t y z L R L' R'
    W V W' V' σ τ τ' sExit tExit P e hL hR hR' hCode hWL hWR hWL' hWR' hτ hτ'

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
