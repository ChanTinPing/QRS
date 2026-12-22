module

public import TrueFourCycleTrimFirstExtra
@[expose] public section

/-! The trimmed one-extra core retains the original physical seed
colour of each ordinary exceptional-face contact. Later births from
the extra are allowed in the full register but never enter this
classification. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

theorem trimOrdinary_parent_preserved {m : ℕ} (L : BirthLog m) (R : ℕ)
    (hP : ∀ i, pivotResource (trimBirthLog L R) i ∈ (trimBirthLog L R).ordinary)
    {e : Edge} (he : e ∈ (trimBirthLog L R).ordinary) :
    (BirthLog.ordinaryOnly (trimBirthLog L R) hP).resourceParent e = L.resourceParent e := by
  let Q := trimBirthLog L R
  let A := BirthLog.ordinaryOnly Q hP
  change A.resourceParent e = L.resourceParent e
  have h' : e ∈ A.ordinary := he
  rcases ordinary_is_seed_or_birth A h' with hs | ⟨i,b,rfl⟩
  · rw [seed_resource_parent_none A hs,seed_resource_parent_none L hs]
  · have hQ := A.resourceParent_birth i b
    have hL := L.resourceParent_birth (earlyBirthIndex L R i).val b
    exact hQ.trans hL.symm

theorem trimSeedAncestor_lifts_actual_registry {m : ℕ} (L : BirthLog m) (R : ℕ)
    (hP : ∀ i, pivotResource (trimBirthLog L R) i ∈ (trimBirthLog L R).ordinary)
    {e a : Edge} (ha : SeedAncestor (BirthLog.ordinaryOnly (trimBirthLog L R) hP) e a)
    (he : e ∈ (trimBirthLog L R).ordinary) : registryAncestor L e a := by
  let Q := trimBirthLog L R
  let A := BirthLog.ordinaryOnly Q hP
  have hSub : A.asResourceForest.nodes ⊆ L.asResourceForest.nodes := by
    intro b hb
    have hO : b ∈ A.ordinary :=
      (ordinary_equals_nodes A (ordinaryOnly_extra_empty Q hP)).symm ▸ hb
    exact L.ordinaryWithin ((trimBirthLog_ordinary_iff L R b).mp hO).1
  have hMono : A.asResourceForest.upOutside ∅ ≤ L.asResourceForest.upOutside ∅ := by
    intro b c h
    have hBo : b ∈ A.ordinary :=
      (ordinary_equals_nodes A (ordinaryOnly_extra_empty Q hP)).symm ▸ h.1
    have hSame := trimOrdinary_parent_preserved L R hP hBo
    have hPa : A.resourceParent b = some c := h.2.2.2.2
    have hPar : L.resourceParent b = some c := hSame.symm.trans hPa
    exact ⟨hSub h.1,hSub h.2.1,h.2.2.1,h.2.2.2.1,hPar⟩
  refine ⟨Finset.mem_union_left _ ha.1,L.ordinaryWithin ((trimBirthLog_ordinary_iff L R e).mp he).1,
    Finset.notMem_empty _,?_⟩
  exact Relation.ReflTransGen.mono hMono e a ha.2

theorem actual_exceptional_ordinary_contact_has_trim_seed {m : ℕ}
    (L : BirthLog m) {T : Offer} {x y : ℕ}
    (hxy : x ≠ y) (he : edge x y ∈ faceEdges T)
    (hOne : L.extra ⊆ {edge x y})
    (hSup : faceEdges T ⊆ insert (edge x y) L.ordinary)
    (hEnabled : enabled L.seed T = true) (hNonbirth : ¬ L.asEnrollment.birthFace T)
    {f : Edge} (hf : f ∈ faceEdges T) (hO : f ∈ L.ordinary) :
    let R := L.resourceRank (edge x y)
    let Q := trimBirthLog L R
    let hP := trimBirthLog_pivots_ordinary_at_unique_extra_rank L (edge x y) hOne
    let A := BirthLog.ordinaryOnly Q hP
    f ∈ A.ordinary ∧ ∃ a, SeedAncestor A f a ∧ registryAncestor L f a := by
  dsimp only
  let R := L.resourceRank (edge x y)
  let Q := trimBirthLog L R
  let hP := trimBirthLog_pivots_ordinary_at_unique_extra_rank L (edge x y) hOne
  let A := BirthLog.ordinaryOnly Q hP
  have hQ : f ∈ Q.ordinary := (trimBirthLog_ordinary_iff L R f).mpr
    ⟨hO,true_exceptional_one_extra_face_rank L hxy he hSup hEnabled hNonbirth f hf⟩
  obtain ⟨a,ha⟩ := seedAncestor_exists A (ordinaryOnly_extra_empty Q hP) hQ
  exact ⟨hQ,a,ha,trimSeedAncestor_lifts_actual_registry L R hP ha hQ⟩

end
end JSP960.TrueFourCycle

