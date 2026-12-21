module

public import TrueFourCycleIndependentOffShortSoleAliasActualRimReadout
@[expose] public section

namespace JSP960.TrueFourCycle

/-- One occurrence of the common meeting label is removed. The
retained pair is ordered, so no symmetry multiplicity is lost. -/
def offShortAliasJoinedRim (L R : List ℕ) : List ℕ :=
  L ++ R.reverse.drop 1

/-- Two rim walks ending at the same fixed vertex are uniquely
recovered from the merged rim and the left length. No positive
length assumption on the arms is needed. -/
theorem off_short_alias_joined_rim_injective
    (L R L' R' : List ℕ) (y : ℕ) (hL : L.length=L'.length)
    (hm : R.reverse.head?=some y) (hm' : R'.reverse.head?=some y)
    (h : offShortAliasJoinedRim L R=offShortAliasJoinedRim L' R') :
    L=L' ∧ R=R' := by
  unfold offShortAliasJoinedRim at h
  have h1 := congrArg (List.take L.length) h
  rw [List.take_left, hL,List.take_left] at h1
  have h2 : R.reverse.drop 1=R'.reverse.drop 1 := by
    rw [h1] at h
    exact List.append_cancel_left h
  have h3 : R.reverse=R'.reverse := by
    cases hR : R.reverse with
    | nil => simp [hR] at hm
    | cons a W =>
      cases hR' : R'.reverse with
      | nil => simp [hR'] at hm'
      | cons a' W' =>
        have ha : a=y := by simpa [hR] using hm
        have ha' : a'=y := by simpa [hR'] using hm'
        have hT : W=W' := by simpa [hR,hR'] using h2
        simp [hR,hR',ha,ha',hT]
  exact ⟨h1,by simpa only [List.reverse_reverse] using congrArg List.reverse h3⟩

end JSP960.TrueFourCycle
