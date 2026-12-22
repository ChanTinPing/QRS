module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkClosedWord
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Exactly one split of a closed word of prescribed length.
The allowed final s is removed before either arm is reconstructed. -/
theorem off_long_root_closed_exact_split
    (s a b : ℕ) (U : List ℕ) (hU : U.length=a+b) :
    ∃! p : List ℕ×List ℕ, p.1.length=a ∧ p.2.length=b ∧
      offLongRootClosedWord s p.1 p.2=s::(U++[s]) := by
  let A := U.take a
  let B := (U.drop a).reverse
  have hA : A.length=a := by unfold A; rw [List.length_take,hU]; omega
  have hB : B.length=b := by unfold B; rw [List.length_reverse,List.length_drop,hU]; omega
  have hEq : offLongRootClosedWord s A B=s::(U++[s]) := by
    unfold offLongRootClosedWord A B
    rw [List.reverse_reverse,List.take_append_drop]
  refine ⟨(A,B),⟨hA,hB,hEq⟩,?_⟩
  rintro ⟨A',B'⟩ ⟨ha,_,he⟩
  exact Prod.ext
    (off_long_root_closed_word_injective s A' B' A B (ha.trans hA.symm) (he.trans hEq.symm)).1
    (off_long_root_closed_word_injective s A' B' A B (ha.trans hA.symm) (he.trans hEq.symm)).2

theorem off_long_root_closed_live_both_arms
    (a b x s : ℕ) (G : Graph) (U : List ℕ) (hU : U.length=a+b)
    (hND : (x::s::U).Nodup)
    (hSpokes : (s::U).toFinset.image (edge x)⊆G.toFinset)
    (hClosed : offShortAliasRimPathEdges (s::(U++[s]))⊆G.toFinset) :
    ∃ A B y z, A.length=a ∧ B.length=b ∧
      offLongRootClosedWord s A B=s::(U++[s]) ∧
      (x::s::A++B).Nodup ∧ (s::A).getLast?=some y ∧ (s::B).getLast?=some z ∧
      insert (edge y z) (offShortAliasRimPathEdges (offShortRootForkRim s A B)) ∪
        ((s::A++B).toFinset.image (edge x)) ⊆ G.toFinset := by
  obtain ⟨⟨A,B⟩,⟨hA,hB,hEq⟩,_⟩ := off_long_root_closed_exact_split s a b U hU
  have hCat : A++B.reverse=U := by
    have h : (A++B.reverse)++[s]=U++[s] := by
      simpa only [List.append_assoc] using (List.cons.inj hEq).2
    exact List.append_cancel_right h
  let y := (s::A).getLast (List.cons_ne_nil _ _)
  let z := (s::B).getLast (List.cons_ne_nil _ _)
  have hy : (s::A).getLast?=some y :=
    List.getLast?_eq_some_getLast (l := s::A) (List.cons_ne_nil _ _)
  have hz : (s::B).getLast?=some z :=
    List.getLast?_eq_some_getLast (l := s::B) (List.cons_ne_nil _ _)
  have hp : (x::s::A++B).Perm (x::s::U) := by
    rw [←hCat]
    exact (((List.reverse_perm B).symm.append_left A).cons s).cons x
  have hSet : (s::A++B).toFinset=(s::U).toFinset :=
    by
      ext v
      simp only [List.mem_toFinset]
      exact (List.Perm.cons_inv hp).mem_iff
  refine ⟨A,B,y,z,hA,hB,hEq,hp.nodup_iff.mpr hND,hy,hz,Finset.union_subset ?_ ?_⟩
  · rwa [←off_long_root_closed_word_edges s y z A B hy hz,hEq]
  · rwa [hSet]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
