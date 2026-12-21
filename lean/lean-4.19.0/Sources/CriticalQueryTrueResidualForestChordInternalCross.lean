module

public import CriticalQueryTrueResidualForestChordGlueComponentTags
public import CriticalQueryTrueResidualForestChordCrossTags
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- A local non-tree pattern containing a within-piece chord. Its
chosen duplicate/second test can be a crossing to a different piece. -/
theorem forest_chord_internal_then_cross (U : Finset V) (F : Finset (V×V))
    (root : V→V) (rank : V→ℕ)
    (e c : V×V) (he : e∈F) (hc : c∈F)
    (heU : e.1∈U ∧ e.2∈U) (hcU : c.1∈U ∧ c.2∈U)
    (heNe : e.1≠e.2)
    (r s : V) (hrs : r≠s)
    (heRoot : root e.1=r ∧ root e.2=r)
    (hcRoot : forestCrossingChord root r s c) :
    ∃ a : V→Option V, ∃ lev : V→ℕ, ∃ late : V→Bool,
      (U.filter (fun j=>(a j).isSome)).card=2 ∧
      ∀ j i,a j=some i →
        i∈U ∧ j∈U ∧ ((i,j)∈F ∨ (j,i)∈F) ∧
        (root i=r) ∧ (root j=r ∨ root j=s) ∧
        (lev (root i)<lev (root j) ∨
          (lev (root i)=lev (root j) ∧
            (rank i<rank j ∨ (rank i=rank j ∧ late i=false ∧ late j=true)))) := by
  classical
  let internal := if rank e.1≤rank e.2 then e else e.swap
  let cross := forestOrientChord root r c
  have hI : internal.1∈U ∧ internal.2∈U ∧ root internal.1=r ∧ root internal.2=r ∧
      internal.1≠internal.2 ∧ rank internal.1≤rank internal.2 ∧
      (internal∈F ∨ internal.swap∈F) := by
    by_cases h : rank e.1≤rank e.2
    · simpa [internal,h] using
        (show e.1∈U ∧ e.2∈U ∧ root e.1=r ∧ root e.2=r ∧ e.1≠e.2 ∧
          rank e.1≤rank e.2 ∧ (e∈F ∨ e.swap∈F) from
          ⟨heU.1,heU.2,heRoot.1,heRoot.2,heNe,h,Or.inl he⟩)
    · have hr := (not_le.mp h).le
      simpa [internal,h] using
        (show e.2∈U ∧ e.1∈U ∧ root e.2=r ∧ root e.1=r ∧ e.2≠e.1 ∧
          rank e.2≤rank e.1 ∧ (e.swap∈F ∨ e∈F) from
          ⟨heU.2,heU.1,heRoot.2,heRoot.1,heNe.symm,hr,Or.inr he⟩)
  obtain ⟨hi1,hi2,hir1,hir2,hin,hiRank,hiF⟩:=hI
  have hCross : root cross.1=r ∧ root cross.2=s := forest_orient_chord_roots root r s hrs c hcRoot
  have hQ : cross.1∈U ∧ cross.2∈U ∧ (cross∈F ∨ cross.swap∈F) := by
    unfold cross forestOrientChord
    split
    · exact ⟨hcU.1,hcU.2,Or.inl hc⟩
    · exact ⟨hcU.2,hcU.1,Or.inr (by simpa using hc)⟩
  obtain ⟨hc1,hc2,hcF⟩:=hQ
  have hDiff : internal.2≠cross.2 := fun h=>hrs (hir2.symm.trans ((congrArg root h).trans hCross.2))
  let a := forestTwoCrossTags internal cross
  let lev := fun x=>if x=r then 0 else 1
  let late := fun x=>decide (x=internal.2)
  refine ⟨a,lev,late,forest_two_cross_tags_card U internal cross hi2 hc2 hDiff,?_⟩
  intro j i h
  unfold a forestTwoCrossTags at h
  split at h
  · rename_i hj
    rw [hj,←Option.some.inj h]
    refine ⟨hi1,hi2,hiF,hir1,Or.inl hir2,Or.inr ⟨by simp [hir1,hir2],?_⟩⟩
    rcases lt_or_eq_of_le hiRank with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h,by simp [late,hin],by simp [late]⟩
  · split at h
    · rename_i hj
      rw [hj,←Option.some.inj h]
      refine ⟨hc1,hc2,hcF,hCross.1,Or.inr hCross.2,Or.inl ?_⟩
      simp [lev,hCross.1,hCross.2,hrs.symm]
    · contradiction
end
end JSP960.CriticalQuery.FixedSample
