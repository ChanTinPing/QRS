module

public import BookJointSurvivalExtraStop
@[expose] public section

/-! Collect the precise physical resources that have to be marked:
ordinary contacts of exceptional faces and both resources of a birth
locus for a noninitial endpoint of an extra. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators

noncomputable def oneExtraContacts (E : Enrollment) (offers : Finset Offer) : Finset Edge :=
  E.extra.biUnion (fun e => (oneExtraFaces E offers e).biUnion (fun t => faceEdges t \ {e}))

noncomputable def multiExtraContacts (E : Enrollment) (offers : Finset Offer) : Finset Edge :=
  (offers.filter (fun t => 2 ≤ (faceEdges t ∩ E.extra).card)).biUnion
    (fun t => faceEdges t ∩ E.ordinary)

noncomputable def BirthLog.incidentBirthMarks {m : ℕ} (L : BirthLog m) : Finset Edge :=
  (extraSupport L.extra).biUnion (fun z => (L.backSlots z).image (edge z))

theorem BirthLog.incidentBirthMarks_card {m : ℕ} (L : BirthLog m) :
    L.incidentBirthMarks.card ≤ 4*L.extra.card := by
  unfold BirthLog.incidentBirthMarks
  calc
    _ ≤ ∑ z ∈ extraSupport L.extra, ((L.backSlots z).image (edge z)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ z ∈ extraSupport L.extra, 2 := Finset.sum_le_sum fun z _ =>
      Finset.card_image_le.trans (L.backSlots_card z)
    _ = 2*(extraSupport L.extra).card := by simp [mul_comm]
    _ ≤ 4*L.extra.card := by
      have h := extraSupport_card_le L.extra
      omega

theorem BirthLog.incidentBirthMarks_mark_locus {m : ℕ} (L : BirthLog m) (i : Fin m)
    (hEnd : L.label i ∈ extraSupport L.extra) (b : Bool) :
    edge (L.label i) (L.parent i b) ∈ L.incidentBirthMarks := by
  apply Finset.mem_biUnion.mpr
  refine ⟨L.label i,hEnd,Finset.mem_image.mpr ⟨L.parent i b,?_,rfl⟩⟩
  rw [L.backSlots_at_birth]
  cases b <;> simp

theorem exceptional_ordinary_contact_marked {E : Enrollment} {offers : Finset Offer}
    {t : Offer} (ht : t ∈ offers) (hOK : E.admitted t) (hB : ¬E.birthFace t)
    {e : Edge} (hF : e ∈ faceEdges t) (hO : e ∈ E.ordinary) :
    e ∈ oneExtraContacts E offers ∪ multiExtraContacts E offers := by
  classical
  by_cases hh : 2 ≤ (faceEdges t ∩ E.extra).card
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨t,Finset.mem_filter.mpr ⟨ht,hh⟩,Finset.mem_inter.mpr ⟨hF,hO⟩⟩)
  obtain ⟨g,hgF,hgX⟩ := exceptional_has_extra hOK hB
  have hDirect : ∀ f ∈ faceEdges t \ {g}, f ∈ E.ordinary := by
    intro f hf
    obtain ⟨hfF,hfg⟩ := Finset.mem_sdiff.mp hf
    rcases Finset.mem_union.mp (hOK.1 hfF) with hfO | hfX
    · exact hfO
    · exfalso
      apply hh
      exact Finset.one_lt_card.mpr
        ⟨f,Finset.mem_inter.mpr ⟨hfF,hfX⟩,g,Finset.mem_inter.mpr ⟨hgF,hgX⟩,
          fun heq => hfg (Finset.mem_singleton.mpr heq)⟩
  have ht1 : t ∈ oneExtraFaces E offers g :=
    Finset.mem_filter.mpr ⟨ht,hgF,hDirect,hOK.2,hB⟩
  have hDiff : e ≠ g := by
    rintro rfl
    exact Finset.disjoint_left.mp E.disjoint hO hgX
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g,hgX,
    Finset.mem_biUnion.mpr ⟨t,ht1,Finset.mem_sdiff.mpr ⟨hF,by simpa using hDiff⟩⟩⟩)

noncomputable def BirthLog.repairMarks {m : ℕ} (L : BirthLog m) (offers : Finset Offer) :
    Finset Edge :=
  (oneExtraContacts L.asEnrollment offers ∪ multiExtraContacts L.asEnrollment offers) ∪
    L.incidentBirthMarks

theorem BirthLog.repairMarks_card {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (a : ℕ) (hSparse : ∀ U, (within U L.seed).card ≤ a*U.card) :
    (L.repairMarks offers).card ≤ (2*a+12)*L.extra.card := by
  have hCanon : ∀ e ∈ L.asEnrollment.extra, e.1 < e.2 := fun e he =>
    L.hostCanonical e (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
  have h1 := one_extra_contacts_card L.asEnrollment offers hCanon
  have h2 := two_extra_contacts_card L.asEnrollment offers a hSparse
  have h3 := L.incidentBirthMarks_card
  unfold BirthLog.repairMarks
  calc
    _ ≤ (oneExtraContacts L.asEnrollment offers ∪ multiExtraContacts L.asEnrollment offers).card +
        L.incidentBirthMarks.card := Finset.card_union_le ..
    _ ≤ (oneExtraContacts L.asEnrollment offers).card +
        (multiExtraContacts L.asEnrollment offers).card + L.incidentBirthMarks.card :=
          Nat.add_le_add_right (Finset.card_union_le ..) _
    _ ≤ 4*L.extra.card + 2*(a+2)*L.extra.card + 4*L.extra.card :=
      Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = (2*a+12)*L.extra.card := by ring

theorem BirthLog.repair_cutpoints_card {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (a : ℕ) (hSparse : ∀ U, (within U L.seed).card ≤ a*U.card) :
    (L.asResourceForest.cutpoints (L.repairMarks offers)).card ≤
      (4*a+24)*L.extra.card := by
  calc
    _ ≤ 2*(L.repairMarks offers).card := L.asResourceForest.cutpoints_card_le _
    _ ≤ 2*((2*a+12)*L.extra.card) := Nat.mul_le_mul_left _ (L.repairMarks_card offers a hSparse)
    _ = _ := by ring

theorem BirthLog.seed_is_root {m : ℕ} (L : BirthLog m) {e : Edge} (he : e ∈ L.seed) :
    L.resourceParent e = none := by
  classical
  have hd := birthResources_disjoint_seed L.seed L.label L.parent L.rank
    (fun e h => by
      have hs := (Finset.mem_filter.mp (L.seedWithin h)).2
      exact ⟨L.initRank _ hs.1,L.initRank _ hs.2⟩) L.freshRank
  have h : ¬ ∃ p : Fin m × Bool, edge (L.label p.1) (L.parent p.1 p.2) = e := by
    rintro ⟨p,h⟩
    exact Finset.disjoint_left.mp hd he (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,h⟩)
  exact dite_eq_right h

/-- Since one root is allocated per distinct seed resource, at most the
number of marks can lose the full root survival factor. -/
theorem BirthLog.untouched_seed_count {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (a : ℕ) (hSparse : ∀ U, (within U L.seed).card ≤ a*U.card) :
    L.seed.card - (2*a+12)*L.extra.card ≤
      (L.seed \ L.asResourceForest.retain (L.repairMarks offers)).card := by
  classical
  let R := L.asResourceForest.retain (L.repairMarks offers)
  have ht : (L.seed ∩ R) ⊆ roots R L.resourceParent := by
    intro e he
    simp only [roots,Finset.mem_filter]
    exact ⟨(Finset.mem_inter.mp he).2,L.seed_is_root (Finset.mem_inter.mp he).1⟩
  have hRoots := branching_roots_le_leaves R L.asResourceForest.parent
    (L.asResourceForest.retain_closed (L.repairMarks offers))
  have hLeaves := Finset.card_le_card (L.asResourceForest.retained_leaves_marked
    (L.repairMarks offers))
  have hCount := Finset.card_le_card ht
  have hBound := L.repairMarks_card offers a hSparse
  have hSum := Finset.card_sdiff_add_card_inter L.seed R
  change L.seed.card - (2*a+12)*L.extra.card ≤ (L.seed \ R).card
  change (branches R L.resourceParent).card + (roots R L.resourceParent).card ≤
    (leaves R L.resourceParent).card at hRoots
  change (leaves R L.resourceParent).card ≤ (L.repairMarks offers).card at hLeaves
  omega

end JSP960.BookJointSurvival
