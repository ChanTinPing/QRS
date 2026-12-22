module

public import CriticalQueryTrueResidualForestChordInternalCross
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- The singleton-piece loop sector selects one ordinary physical
test after a depth-compatible within-piece endpoint ordering. -/
theorem forest_chord_one_internal (U : Finset V) (F : Finset (V×V))
    (root : V→V) (rank : V→ℕ) (e : V×V) (he : e∈F)
    (heU : e.1∈U ∧ e.2∈U) (heNe : e.1≠e.2)
    (r : V) (heRoot : root e.1=r ∧ root e.2=r) :
    ∃ a : V→Option V, ∃ late : V→Bool,
      (U.filter (fun j=>(a j).isSome)).card=1 ∧
      ∀ j i,a j=some i →
        i∈U ∧ j∈U ∧ ((i,j)∈F ∨ (j,i)∈F) ∧
        root i=r ∧ root j=r ∧
        (rank i<rank j ∨ (rank i=rank j ∧ late i=false ∧ late j=true)) := by
  classical
  let v := if rank e.1≤rank e.2 then e else e.swap
  have hI : v.1∈U ∧ v.2∈U ∧ root v.1=r ∧ root v.2=r ∧
      v.1≠v.2 ∧ rank v.1≤rank v.2 ∧ (v∈F ∨ v.swap∈F) := by
    by_cases h : rank e.1≤rank e.2
    · simp only [v,ite_eq_left h]
      exact ⟨heU.1,heU.2,heRoot.1,heRoot.2,heNe,h,Or.inl he⟩
    · have h' := (not_le.mp h).le
      simp only [v,ite_eq_right h]
      exact ⟨heU.2,heU.1,heRoot.2,heRoot.1,heNe.symm,h',Or.inr (by simpa using he)⟩
  obtain ⟨h1,h2,hr1,hr2,hn,hRank,hF⟩:=hI
  let a := fun j=>if j=v.2 then some v.1 else none
  let late := fun j=>decide (j=v.2)
  have hS : (U.filter (fun j=>(a j).isSome))={v.2} := by
    ext j
    by_cases hj : j=v.2 <;> simp [a,hj,h2]
  refine ⟨a,late,by rw [hS,card_singleton],?_⟩
  intro j i h
  by_cases hj : j=v.2
  · have hi : v.1=i := Option.some.inj (by simpa [a,hj] using h)
    rw [hj,←hi]
    refine ⟨h1,h2,hF,hr1,hr2,?_⟩
    rcases lt_or_eq_of_le hRank with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h,by simp [late,hn],by simp [late]⟩
  · simp [a,hj] at h

/-- The two-piece multiple-crossing sector gives a legal two-target
certificate whichever physical side must be exposed later. -/
theorem forest_chord_two_cross_schedule (U : Finset V) (F : Finset (V×V))
    (root : V→V) (r s : V) (hrs : r≠s) (e c : V×V)
    (he : e∈F) (hc : c∈F)
    (heU : e.1∈U ∧ e.2∈U) (hcU : c.1∈U ∧ c.2∈U)
    (heR : forestCrossingChord root r s e) (hcR : forestCrossingChord root r s c)
    (hNe : e≠c) (hSwap : e≠c.swap) :
    ∃ a : V→Option V, ∃ lev : V→ℕ,
      (U.filter (fun j=>(a j).isSome)).card=2 ∧
      ∀ j i,a j=some i →
        i∈U ∧ j∈U ∧ ((i,j)∈F ∨ (j,i)∈F) ∧
        (root i=r ∨ root i=s) ∧ (root j=r ∨ root j=s) ∧ lev (root i)<lev (root j) := by
  classical
  have localSchedule (a b : V) (hab : a≠b)
      (hE : forestCrossingChord root a b e) (hC : forestCrossingChord root a b c)
      (hDn : (forestOrientChord root a e).2≠(forestOrientChord root a c).2) :
      ∃ tags : V→Option V, ∃ lev : V→ℕ,
        (U.filter (fun j=>(tags j).isSome)).card=2 ∧
        ∀ j i,tags j=some i → i∈U ∧ j∈U ∧ ((i,j)∈F ∨ (j,i)∈F) ∧
          root i=a ∧ root j=b ∧ lev (root i)<lev (root j) := by
    let E := forestOrientChord root a e
    let C := forestOrientChord root a c
    have hEr : root E.1=a ∧ root E.2=b := forest_orient_chord_roots root a b hab e hE
    have hCr : root C.1=a ∧ root C.2=b := forest_orient_chord_roots root a b hab c hC
    have hET : E.1∈U ∧ E.2∈U ∧ (E∈F ∨ E.swap∈F) := by
      unfold E forestOrientChord
      split
      · exact ⟨heU.1,heU.2,Or.inl he⟩
      · exact ⟨heU.2,heU.1,Or.inr (by simpa using he)⟩
    have hCT : C.1∈U ∧ C.2∈U ∧ (C∈F ∨ C.swap∈F) := by
      unfold C forestOrientChord
      split
      · exact ⟨hcU.1,hcU.2,Or.inl hc⟩
      · exact ⟨hcU.2,hcU.1,Or.inr (by simpa using hc)⟩
    let tags := forestTwoCrossTags E C
    let lev := fun x=>if x=a then 0 else 1
    refine ⟨tags,lev,forest_two_cross_tags_card U E C hET.2.1 hCT.2.1 hDn,?_⟩
    intro j i h
    unfold tags forestTwoCrossTags at h
    split at h
    · rename_i hj
      rw [hj,←Option.some.inj h]
      exact ⟨hET.1,hET.2.1,hET.2.2,hEr.1,hEr.2,by simp [lev,hEr.1,hEr.2,hab.symm]⟩
    · split at h
      · rename_i hj
        rw [hj,←Option.some.inj h]
        exact ⟨hCT.1,hCT.2.1,hCT.2.2,hCr.1,hCr.2,by simp [lev,hCr.1,hCr.2,hab.symm]⟩
      · contradiction
  rcases forest_two_crossing_chords_distinct_reads root r s hrs e c heR hcR hNe hSwap with h|h
  · obtain ⟨a,lev,hCard,ha⟩:=localSchedule r s hrs heR hcR h
    exact ⟨a,lev,hCard,fun j i h=>by
      obtain ⟨hi,hj,he,hr,hs,hl⟩:=ha j i h
      exact ⟨hi,hj,he,Or.inl hr,Or.inr hs,hl⟩⟩
  · obtain ⟨a,lev,hCard,ha⟩:=localSchedule s r hrs.symm heR.symm hcR.symm h
    exact ⟨a,lev,hCard,fun j i h=>by
      obtain ⟨hi,hj,he,hs,hr,hl⟩:=ha j i h
      exact ⟨hi,hj,he,Or.inr hs,Or.inl hr,hl⟩⟩
end
end JSP960.CriticalQuery.FixedSample
