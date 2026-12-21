module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkRectangle
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- At given ordered arm lengths, a literal ordered simple rim has
one inverse, including the cases where either side is empty. The
root's other vertex is read at the original join position a. -/
theorem off_native_true_root_fork_layout_inverse (R : List ℕ) (a b : ℕ)
    (hLen : R.length=a+b+1) :
    ∃! v : ℕ×List ℕ×List ℕ,
      v.2.1.length=a ∧ v.2.2.length=b ∧ offShortRootForkRim v.1 v.2.1 v.2.2=R := by
  let P := R.take (a+1)
  let B := R.drop (a+1)
  have hP : P.length=a+1 := by simp [P,List.length_take,Nat.min_eq_left (by omega : a+1≤R.length)]
  have hB : B.length=b := by simp [B,List.length_drop]; omega
  have hRev : P.reverse.length=a+1 := by simpa using hP
  cases hL : P.reverse with
  | nil => simp [hL] at hRev
  | cons s A =>
    have hA : A.length=a := by simp [hL] at hRev; omega
    have hEq : offShortRootForkRim s A B=R := by
      unfold offShortRootForkRim
      rw [←hL,List.reverse_reverse]
      exact List.take_append_drop _ _
    refine ⟨(s,A,B),⟨hA,hB,hEq⟩,?_⟩
    rintro ⟨t,A',B'⟩ ⟨hA',_,hEq'⟩
    obtain ⟨hS,hA'',hB''⟩ := off_short_true_root_fork_rim_injective
      t s A' B' A B (hA'.trans hA.symm) (hEq'.trans hEq.symm)
    simp [hS,hA'',hB'']

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
