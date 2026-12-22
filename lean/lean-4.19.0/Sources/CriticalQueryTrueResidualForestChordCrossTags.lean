module

public import CriticalQueryTrueResidualForestChordActualCutEvent
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestTwoCrossTags (e f : V×V) (j : V) : Option V :=
  if j=e.2 then some e.1 else if j=f.2 then some f.1 else none

theorem forest_two_cross_tags_card (U : Finset V) (e f : V×V)
    (he : e.2∈U) (hf : f.2∈U) (hd : e.2≠f.2) :
    (U.filter (fun i=>(forestTwoCrossTags e f i).isSome)).card=2 := by
  have hSet : U.filter (fun i=>(forestTwoCrossTags e f i).isSome)={e.2,f.2} := by
    ext i
    simp only [mem_filter,mem_insert,mem_singleton]
    by_cases h : i=e.2
    · subst i; simp [forestTwoCrossTags,he]
    · by_cases h' : i=f.2
      · subst i; simp [forestTwoCrossTags,h,hf]
      · simp [forestTwoCrossTags,h,h']
  simp [hSet,hd]

theorem forest_two_cross_tags_support (U : Finset V) (root : V→V) (first last : V)
    (hn : first≠last) (e f : V×V)
    (hE : e.1∈U ∧ root e.1=first ∧ root e.2=last)
    (hF : f.1∈U ∧ root f.1=first ∧ root f.2=last) :
    ∀ j i, forestTwoCrossTags e f j=some i →
      i∈U ∧ root i=first ∧ root j≠first := by
  intro j i h
  unfold forestTwoCrossTags at h
  split at h
  · rename_i hh
    subst j
    have h' : e.1=i := Option.some.inj h
    subst i
    exact ⟨hE.1,hE.2.1,hE.2.2.trans_ne hn.symm⟩
  · split at h
    · rename_i hh
      subst j
      have h' : f.1=i := Option.some.inj h
      subst i
      exact ⟨hF.1,hF.2.1,hF.2.2.trans_ne hn.symm⟩
    · contradiction

theorem forest_clean_for_cross_tag {X : Type*} (G : SimpleGraph X) (t : ForestShape)
    (g : ForestPosition t→X) (e f : ForestPosition t×ForestPosition t)
    (he : forestCleanChord G t ((forest_labeling_positions_equiv t).symm g) e.1 e.2)
    (hf : forestCleanChord G t ((forest_labeling_positions_equiv t).symm g) f.1 f.2)
    (i j : ForestPosition t) (h : forestTwoCrossTags e f j=some i) :
    forestLaterClean G ((forestPosParent t j).map g) (g i) (g j) := by
  let F := (forest_labeling_positions_equiv t).symm g
  have hEq (j : ForestPosition t) : forestPosLabel t F j=g j := by
    rw [←forest_labeling_positions_apply]
    exact congrFun ((forest_labeling_positions_equiv t).apply_symm_apply g) j
  have prove (a b : ForestPosition t) (h : forestCleanChord G t F a b) :
      forestLaterClean G ((forestPosParent t b).map g) (g a) (g b) := by
    have h' := forest_clean_chord_later_parent G t F a b h
    have hPar : forestPosParentLabel t F none b=((forestPosParent t b).map g) := by
      unfold forestPosParentLabel
      cases hB : forestPosParent t b <;> simp [hEq]
    rw [hPar,hEq,hEq] at h'
    exact h'
  unfold forestTwoCrossTags at h
  split at h
  · rename_i hh
    subst j
    have h' : e.1=i := Option.some.inj h
    subst i
    exact prove _ _ he
  · split at h
    · rename_i hh
      subst j
      have h' : f.1=i := Option.some.inj h
      subst i
      exact prove _ _ hf
    · contradiction
end
end JSP960.CriticalQuery.FixedSample
