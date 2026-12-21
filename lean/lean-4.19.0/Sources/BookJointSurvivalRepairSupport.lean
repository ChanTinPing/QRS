module

public import BookJointSurvivalPositivePath
@[expose] public section

/-! Finite witness support: at most one actual root path per marked
nonseed resource. The union, including all defect endpoints, has
linear size in the raw depth times the number of extra charges. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits Timeline PhysicalInvocation
open scoped BigOperators

theorem BirthLog.incidentBirthMarks_subset_ordinary {m : ℕ} (L : BirthLog m) :
    L.incidentBirthMarks ⊆ L.ordinary := by
  classical
  intro e he
  obtain ⟨z,hz,hm⟩ := Finset.mem_biUnion.mp he
  obtain ⟨x,hx,hE⟩ := Finset.mem_image.mp hm
  by_cases h : ∃ i, L.label i = z
  · obtain ⟨i,rfl⟩ := h
    rw [L.backSlots_at_birth] at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,false),Finset.mem_univ _,hE⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,true),Finset.mem_univ _,hE⟩)
  · simp [BirthLog.backSlots,h] at hx

theorem BirthLog.repairMarks_subset_ordinary {m : ℕ} (L : BirthLog m) (offers : Finset Offer) :
    L.repairMarks offers ⊆ L.ordinary := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · rcases Finset.mem_union.mp he with he | he
    · obtain ⟨f,_,he'⟩ := Finset.mem_biUnion.mp he
      obtain ⟨t,ht,hex⟩ := Finset.mem_biUnion.mp he'
      have hh : f ∈ faceEdges t ∧ faceEdges t \ {f} ⊆ L.asEnrollment.ordinary ∧
          enabled L.asEnrollment.seed t = true ∧ ¬ L.asEnrollment.birthFace t := by
        classical
        simp only [oneExtraFaces,Finset.mem_filter] at ht
        exact ht.2
      exact hh.2.1 hex
    · obtain ⟨t,_,hm⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_inter.mp hm).2
  · exact L.incidentBirthMarks_subset_ordinary he

section Canonical
noncomputable local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {L : ℕ}

noncomputable def pathLabels (ps : List (OfferType os)) : Finset ℕ :=
  letI : DecidableEq (OfferType os) := Classical.decEq _
  ps.toFinset.biUnion fun a => faceVerts a.val

theorem pathLabels_card_le (ps : List (OfferType os)) :
    (pathLabels ps).card ≤ 3 * ps.length := by
  let : DecidableEq (OfferType os) := Classical.decEq _
  have hh : (pathLabels ps).card ≤ 3 * ps.toFinset.card := by
    unfold pathLabels
    calc
      _ ≤ ∑ a ∈ ps.toFinset, (faceVerts a.val).card := Finset.card_biUnion_le
      _ = 3 * ps.toFinset.card := by simp [faceVerts_card,mul_comm]
  exact hh.trans (Nat.mul_le_mul_left 3 (List.toFinset_card_le _))

structure PathMark (fuel : ℕ) (candidates : List (Call Root g os L))
    (get : Address Root g os L → ℝ) (e : Edge) where
  root : Call Root g os L
  rootMember : root ∈ candidates
  last : Address Root g os L
  path : List (OfferType os)
  nonempty : path ≠ []
  depth : path.length ≤ fuel
  entered : (ancestryAddresses root path).getLast? = some last
  physical : e ∈ (physicalCall (nextCall last)).focus
  checks : ∀ q ∈ RetainedChecks.selectedChecks fuel root path ((ancestryAddresses root path).map get),
    ∀ keep, ((q.program keep).run get).2 = true

private theorem map_ancestry_snd (c : Call Root g os L) (ps : List (OfferType os)) :
    (ancestryAddresses c ps).map Prod.snd = ps := by
  induction ps generalizing c with
  | nil => rfl
  | cons T ps ih => simp [ancestryAddresses,ih]

theorem PathMark.terminal_type_on_path {fuel : ℕ} {cs : List (Call Root g os L)}
    {get : Address Root g os L → ℝ} {e : Edge} (S : PathMark fuel cs get e) :
    S.last.2 ∈ S.path := by
  rw [← map_ancestry_snd S.root S.path]
  apply List.mem_map_of_mem
  have hm : S.last ∈ (ancestryAddresses S.root S.path).getLast? := by simp [S.entered]
  obtain ⟨hh,he⟩ := List.mem_getLast?_eq_getLast hm
  rw [he]
  exact List.getLast_mem hh

theorem PathMark.endpoints_in_path {fuel : ℕ} {cs : List (Call Root g os L)}
    {get : Address Root g os L → ℝ} {e : Edge} (S : PathMark fuel cs get e) :
    e.1 ∈ pathLabels S.path ∧ e.2 ∈ pathLabels S.path := by
  obtain ⟨f,hF,rfl⟩ := Finset.mem_map.mp S.physical
  have hm : f.val ∈ S.last.2.val.edges ∧ f.val ∉ physicalFocus S.last.1.focus := by
    simpa [nextCall] using hF
  have hEnds := face_edge_endpoints (mem_faceEdges.mpr hm.1)
  have hSub : faceVerts S.last.2.val ⊆ pathLabels S.path := by
    intro x hx
    simp only [pathLabels,Finset.mem_biUnion,List.mem_toFinset]
    exact ⟨S.last.2,S.terminal_type_on_path,hx⟩
  exact ⟨hSub hEnds.1,hSub hEnds.2⟩

/-- At depth cutoff D, actual marked ancestry has at most 3D label
slots per marked nonseed resource, with all prior successful cutoff
checks still available. The support is not the whole realized assay. -/
theorem canonical_repair_path_support
    (hinit : ∀ T ∈ os, Eligible g T) (get : Address Root g os L → ℝ)
    (fuel : ℕ) (t : ℝ) (cs : List (Call Root g os L))
    (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hRoots : ∀ c ∈ cs, coversFocus seen (physicalCall c).focus)
    (a : ℕ) (hSparse : ∀ U, (within U seed).card ≤ a*U.card) :
    let P₀ := actualPresentation Root g os L hinit
    let snap := (timedBook_safe P₀ get fuel t cs seen hRoots).birthLog P₀
      (fun T hT e he => List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he)))
      hCanon hSeed
    let marks := snap.repairMarks os.toFinset \ seed
    ∃ choosePath : ∀ e, e ∈ marks → PathMark fuel cs get e,
      ∃ support : Finset ℕ,
        extraSupport seed ∪ extraSupport snap.extra ⊆ support ∧
        (∀ e (he : e ∈ marks), pathLabels (choosePath e he).path ⊆ support) ∧
        support.card ≤ 2*seed.card + 2*snap.extra.card + (3*fuel)*((2*a+12)*snap.extra.card) := by
  classical
  intro P₀ snap marks
  have hWitness (e : Edge) (he : e ∈ marks) : Nonempty (PathMark fuel cs get e) := by
    have hIn := (Finset.mem_sdiff.mp he).1
    have hOrd := snap.repairMarks_subset_ordinary os.toFinset hIn
    have hNot := (Finset.mem_sdiff.mp he).2
    obtain ⟨o,hE,c,hC,path,hN,hD,hP,hCheck⟩ :=
      canonical_birth_resource_path hinit get fuel t cs seed seen hCanon hSeed hRoots e hOrd hNot
    exact ⟨⟨c,hC,o,path,hN,hD,hP,hE,hCheck⟩⟩
  let choosePath := fun e he => Classical.choice (hWitness e he)
  let supports := marks.attach.biUnion (fun e => pathLabels (choosePath e.val e.property).path)
  refine ⟨choosePath,(extraSupport seed ∪ extraSupport snap.extra) ∪ supports,
    Finset.subset_union_left,?_,?_⟩
  · intro e he x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨⟨e,he⟩,Finset.mem_attach _ _,hx⟩)
  · have hMarks : marks.card ≤ (2*a+12)*snap.extra.card :=
      (Finset.card_le_card Finset.sdiff_subset).trans (snap.repairMarks_card _ a hSparse)
    have hSc : supports.card ≤ (3*fuel)*marks.card := by
      calc
        _ ≤ ∑ e ∈ marks.attach, (pathLabels (choosePath e.val e.property).path).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ marks.attach, 3*fuel := Finset.sum_le_sum fun e _ =>
          (pathLabels_card_le _).trans (Nat.mul_le_mul_left _ ((choosePath e.val e.property).depth))
        _ = _ := by simp [mul_comm]
    have hSep := Finset.card_union_le (extraSupport seed) (extraSupport snap.extra)
    have h1 := extraSupport_card_le seed
    have h2 := extraSupport_card_le snap.extra
    calc
      _ ≤ (extraSupport seed ∪ extraSupport snap.extra).card + supports.card :=
        Finset.card_union_le ..
      _ ≤ (2*seed.card+2*snap.extra.card)+(3*fuel)*marks.card :=
        Nat.add_le_add (hSep.trans (Nat.add_le_add h1 h2)) hSc
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hMarks) _

end Canonical
end JSP960.BookJointSurvival
