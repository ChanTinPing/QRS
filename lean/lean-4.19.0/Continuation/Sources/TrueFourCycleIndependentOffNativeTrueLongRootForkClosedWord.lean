module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkRootFibre
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Start at s, follow the first selected arm, cross the sole seam,
then follow the second selected arm backwards. The last s is the
prescribed closure, not a second selected label. -/
def offLongRootClosedWord (s : ℕ) (A B : List ℕ) : List ℕ :=
  s::(A++B.reverse++[s])

theorem off_long_root_closed_word_split
    (s : ℕ) (A B : List ℕ) :
    (offLongRootClosedWord s A B).take (A.length+1)=s::A ∧
    ((offLongRootClosedWord s A B).drop (A.length+1)).reverse=s::B := by
  unfold offLongRootClosedWord
  have hEq : s::(A++B.reverse++[s])=(s::A)++(B.reverse++[s]) := by simp [List.append_assoc]
  rw [hEq]
  change (((s::A)++(B.reverse++[s])).take (s::A).length=s::A) ∧
    ((((s::A)++(B.reverse++[s])).drop (s::A).length).reverse=s::B)
  simp [List.take_left,List.drop_left]

theorem off_long_root_closed_word_injective
    (s : ℕ) (A B A' B' : List ℕ) (hA : A.length=A'.length)
    (h : offLongRootClosedWord s A B=offLongRootClosedWord s A' B') :
    A=A' ∧ B=B' := by
  have h₁ := off_long_root_closed_word_split s A B
  have h₂ := off_long_root_closed_word_split s A' B'
  rw [h,hA] at h₁
  exact ⟨(List.cons.inj (h₁.1.symm.trans h₂.1)).2,
    (List.cons.inj (h₁.2.symm.trans h₂.2)).2⟩

theorem off_long_root_closed_word_clean
    (x s : ℕ) (A B : List ℕ) (h : (x::s::A++B).Nodup) :
    (s::A++B.reverse).Nodup ∧ x∉s::A++B.reverse := by
  have hP' : (A++B.reverse).Perm (A++B) := (List.reverse_perm B).append_left A
  have hP : (x::s::A++B.reverse).Perm (x::s::A++B) := (hP'.cons s).cons x
  have hND := List.nodup_cons.mp (hP.nodup_iff.mpr h)
  exact ⟨hND.2,hND.1⟩

/-- The exact path support is an arm union plus one seam; no weight
is incurred by the merely conventional repeated final root vertex. -/
theorem off_long_root_closed_word_edges
    (s y z : ℕ) (A B : List ℕ)
    (hy : (s::A).getLast?=some y) (hz : (s::B).getLast?=some z) :
    offShortAliasRimPathEdges (offLongRootClosedWord s A B) =
      insert (edge y z) (offShortAliasRimPathEdges (offShortRootForkRim s A B)) := by
  have hz' : ((s::B).reverse).head?=some z := by simpa only [List.head?_reverse] using hz
  have hEq : offLongRootClosedWord s A B=(s::A)++(s::B).reverse := by
    simp [offLongRootClosedWord,List.append_assoc]
  rw [hEq,off_short_true_root_fork_rim_path]
  have hW : (s::B).reverse≠[] := by simp
  cases hR : (s::B).reverse with
  | nil => exact False.elim (hW hR)
  | cons u Q =>
    have huz : u=z := by simpa [hR] using hz'
    subst u
    rw [off_short_alias_rim_path_append_at_last _ _ y hy]
    have hRev := off_short_alias_rim_path_reverse (s::B)
    rw [hR] at hRev
    change (offShortAliasRimPathEdges (s::A) ∪ insert (edge y z) (offShortAliasRimPathEdges (z::Q))) =
      insert (edge y z) (offShortAliasRimPathEdges (s::A) ∪ offShortAliasRimPathEdges (s::B))
    rw [hRev]
    ext e
    simp [or_left_comm,or_comm,or_assoc]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
