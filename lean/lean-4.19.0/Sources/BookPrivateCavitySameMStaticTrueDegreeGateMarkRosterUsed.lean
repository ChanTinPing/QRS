module

public import BookPrivateCavitySameMStaticTrueDegreeGateDirectCurvature
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [DecidableEq I]

theorem degree_gate_one_marks_roster (L : List I) (hL : L.Nodup) (q : I) (R : List I)
    (h : (q,R)∈degreeGateOneMarks L) :
    q∈L ∧ R.Nodup ∧ R.toFinset=L.toFinset.erase q := by
  induction L generalizing q R with
  | nil => simp [degreeGateOneMarks] at h
  | cons a L ih =>
    obtain ⟨hA,hTail⟩ := List.nodup_cons.mp hL
    rcases List.mem_cons.mp h with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨List.mem_cons_self,hTail,by simp [List.toFinset_cons,hA]⟩
    · obtain ⟨⟨z,S⟩,hZ,he⟩ := List.mem_map.mp he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      obtain ⟨hz,hn,hs⟩ := ih hTail z S hZ
      have hNot : a∉S := by
        intro H
        have H' := List.mem_toFinset.mpr H
        rw [hs] at H'
        exact hA (List.mem_toFinset.mp (mem_of_mem_erase H'))
      have hne : a≠z := fun h=>hA (h.symm ▸ hz)
      refine ⟨List.mem_cons_of_mem _ hz,List.nodup_cons.mpr ⟨hNot,hn⟩,?_⟩
      rw [List.toFinset_cons,hs]
      ext y
      by_cases hy : y=a <;> simp_all [Finset.mem_erase]

theorem degree_gate_two_marks_roster (L : List I) (hL : L.Nodup) (q r : I) (R : List I)
    (h : (q,r,R)∈degreeGateTwoMarks L) :
    q∈L ∧ r∈L ∧ q≠r ∧ R.Nodup ∧ R.toFinset=(L.toFinset.erase q).erase r := by
  induction L generalizing q r R with
  | nil => simp [degreeGateTwoMarks] at h
  | cons a L ih =>
    obtain ⟨hA,hTail⟩ := List.nodup_cons.mp hL
    rw [degreeGateTwoMarks,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨⟨u,S⟩,hu,he⟩ := List.mem_map.mp h
      obtain ⟨rfl,hh⟩ := Prod.mk.inj he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      obtain ⟨hu,hn,hs⟩ := degree_gate_one_marks_roster L hTail _ _ hu
      have hne : a≠u := fun h=>hA (h.symm ▸ hu)
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hu,hne,hn,
        by simp [List.toFinset_cons,hA,hs]⟩
    · obtain ⟨⟨u,v,S⟩,hu,he⟩ := List.mem_map.mp h
      obtain ⟨rfl,hh⟩ := Prod.mk.inj he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      obtain ⟨hu,hv,hne,hn,hs⟩ := ih hTail u v S hu
      have hNot : a∉S := by
        intro H
        have H' := List.mem_toFinset.mpr H
        rw [hs] at H'
        exact hA (List.mem_toFinset.mp (mem_of_mem_erase (mem_of_mem_erase H')))
      have hNu : u≠a := fun h=>hA (h ▸ hu)
      have hNv : v≠a := fun h=>hA (h ▸ hv)
      refine ⟨List.mem_cons_of_mem _ hu,List.mem_cons_of_mem _ hv,hne,List.nodup_cons.mpr ⟨hNot,hn⟩,?_⟩
      rw [List.toFinset_cons,hs]
      ext y
      by_cases hy : y=a <;> simp_all [Finset.mem_erase]
      exact ⟨Ne.symm hNv,Ne.symm hNu⟩

theorem degree_gate_mark_remainder_perm (L : List I) (hL : L.Nodup)
    (q r : I) (R : List I) (h : (q,r,R)∈degreeGateTwoMarks L) :
    R.Perm ((L.toFinset.erase q).erase r).toList := by
  obtain ⟨_,_,_,hN,hF⟩ := degree_gate_two_marks_roster L hL q r R h
  apply (List.perm_ext_iff_of_nodup hN (Finset.nodup_toList _)).mpr
  intro u
  rw [Finset.mem_toList,←hF,List.mem_toFinset]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
