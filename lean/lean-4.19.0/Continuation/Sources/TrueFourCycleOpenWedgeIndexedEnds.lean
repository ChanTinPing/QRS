module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeIndexedPath
public import TrueFourCycleOpenWedgeFirstExtraFrame
public import TrueFourCycleNativeActualConeIndex
@[expose] public section

/-! The actual forward clean-frame replay now produces exactly
the Fin-indexed physical cone model, including the base triangle
position, not merely a graph with an isomorphic unlabelled shape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section

variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 18500000 in
theorem genuine_open_wedge_path_realizes_indexed_cone_with_ends
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {T : Offer} {full : List (Action C O)}
    (h : Chronology P (faceVerts T) full) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (rim : Edge)
    (hOne : (h.birthLog P hHost hCanon hSeed).extra={rim})
    (v r s : ℕ) (ht : faceVerts T={v,r,s})
    (F : let L := h.birthLog P hHost hCanon hSeed
         let Q := trimBirthLog L (L.resourceRank rim)
         let hP := trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hOne)
         SeedAnchoredOneExtraPath (BirthLog.ordinaryOnly Q hP).asEnrollment v r s rim)
    (hN : F.labels.Nodup) (hLen : 3≤F.labels.length) :
    ∃ (J : ℕ) (xs : Fin (J+1)↪ℕ),
      2≤J ∧ (∀ i,v≠xs i) ∧ xs 0=r ∧ xs (Fin.last J)=s ∧ faceEdges T=conePathSeed v xs ∧
      within (conePathVertices v xs) g.toFinset=conePathCore v xs ∧
      conePathVertices v xs⊆advance P (faceVerts T) full ∧
      Chronology P (conePathVertices v xs) full ∧
      extraSnapshot P (conePathCore v xs) (conePathVertices v xs) full=∅ := by
  classical
  let L := h.birthLog P hHost hCanon hSeed
  let R := L.resourceRank rim
  let Q := trimBirthLog L R
  let hP := trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hOne)
  let A := BirthLog.ordinaryOnly Q hP
  have hT := ht
  have hne : v≠r ∧ v≠s ∧ r≠s := by
    have hC := faceVerts_card T
    rw [hT] at hC
    refine ⟨?_,?_,?_⟩
    · intro h
      rw [h] at hC
      have hE : ({r,r,s}:Finset ℕ)={r,s} := by ext u; simp
      rw [hE] at hC
      have hB : ({r,s}:Finset ℕ).card≤2 := Finset.card_le_two
      omega
    · intro h
      rw [h] at hC
      have hE : ({s,r,s}:Finset ℕ)={r,s} := by ext u; simp [or_comm,or_left_comm]
      rw [hE] at hC
      have hB : ({r,s}:Finset ℕ).card≤2 := Finset.card_le_two
      omega
    · intro h
      rw [h] at hC
      have hE : ({v,s,s}:Finset ℕ)={v,s} := by ext u; simp
      rw [hE] at hC
      have hB : ({v,s}:Finset ℕ).card≤2 := Finset.card_le_two
      omega
  have hv : v∈faceVerts T := by rw [hT]; simp
  have hr : r∈faceVerts T := by rw [hT]; simp
  have hs : s∈faceVerts T := by rw [hT]; simp
  have hLeft : edge v r∈faceEdges T := edge_mem_faceEdges_iff.mpr ⟨hv,hr,hne.1⟩
  have hRight : edge v s∈faceEdges T := edge_mem_faceEdges_iff.mpr ⟨hv,hs,hne.2.1⟩
  have hRS : edge r s∈faceEdges T := edge_mem_faceEdges_iff.mpr ⟨hr,hs,hne.2.2⟩
  let S := insert v F.labels.toFinset
  let core := within S g.toFinset
  obtain ⟨hSFull,hSeedCore,hCh,hClean⟩ :=
    literal_open_frame_preplants_clean_same_actions P hHost h hCanon hSeed rim hOne hv hr hs hLeft hRight F hT
  let F₁ := lift_trimmed_seed_anchored_arm L R hP F.forward
  let F₂ := lift_trimmed_seed_anchored_arm L R hP F.backward
  have hKnown (e : Edge) (he : e∈L.ordinary) : e∈g.toFinset :=
    (Finset.mem_filter.mp (L.ordinaryWithin he)).1
  have hV : ∀ u∈F.labels,edge v u∈L.ordinary := by
    intro u hu
    simp only [SeedAnchoredOneExtraPath.labels,List.mem_append,List.mem_reverse] at hu
    rcases hu with hu|hu
    · exact anchorLink_chain_has_ordinary_spokes F₁.rest (Finset.mem_union_left _ hLeft) F₁.edges u hu
    · exact anchorLink_chain_has_ordinary_spokes F₂.rest (Finset.mem_union_left _ hRight) F₂.edges u hu
  have hvN : v∉F.labels := by
    intro hz
    have hBad := hCanon (edge v v) (hKnown _ (hV v hz))
    rw [edge_of_le le_rfl] at hBad
    exact (lt_irrefl v hBad)
  have hC : F.labels.Chain' (fun x y=>edge x y∈g.toFinset) := by
    have hF₁ : (r::F.forward.rest).Chain' (fun x y=>edge x y∈g.toFinset) :=
      F₁.edges.imp (fun x y h=>hKnown _ h.2.2.2.2.2.1)
    have hF₂ : (s::F.backward.rest).reverse.Chain' (fun x y=>edge x y∈g.toFinset) := by
      apply List.chain'_reverse.mpr
      apply F₂.edges.imp
      intro x y h
      change edge y x∈g.toFinset
      rw [edge_comm y x]
      exact hKnown _ h.2.2.2.2.2.1
    apply hF₁.append hF₂
    intro x hx y hy
    rw [F.forward.endAt] at hx
    rw [List.head?_reverse,F.backward.endAt] at hy
    have hx' : x=F.ltip := (show F.ltip=x by simpa using hx).symm
    have hy' : y=F.rtip := (show F.rtip=y by simpa using hy).symm
    rw [hx',hy',F.rimEdge]
    have hX : rim∈L.extra := hOne.symm ▸ Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX).1).1
  have hN₁ : faceVerts T⊆S := by
    rw [hT]
    intro un hU
    simp only [Finset.mem_insert,Finset.mem_singleton] at hU
    rcases hU with rfl|rfl|rfl
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      simp [SeedAnchoredOneExtraPath.labels]
    · apply Finset.mem_insert_of_mem
      simp [SeedAnchoredOneExtraPath.labels]
  have hSJoin : faceVerts T∪S=S := Finset.union_eq_right.mpr hN₁
  have hCard := (clean_preplant_reverse_exact_real_extra P hHost h hCanon hSeed
    (show core⊆within (faceVerts T∪S) g.toFinset by rw [hSJoin])
    hSFull (show extraSnapshot P core (faceVerts T∪S) full=∅ by rwa [hSJoin])).2
  have hSize : core.card=2*F.labels.length := by
    rw [h.extraSnapshot_eq P hHost hCanon hSeed,hOne,Finset.card_singleton,hSJoin,
      faceEdges_card,faceVerts_card] at hCard
    have hSSize : S.card=1+F.labels.length := by
      unfold S
      rw [Finset.card_insert_of_not_mem (fun hz=>hvN (List.mem_toFinset.mp hz)),
        List.toFinset_card_of_nodup hN]
      omega
    omega
  have hHead : F.labels.head?=some r := by simp [SeedAnchoredOneExtraPath.labels]
  have hLast : F.labels.getLast?=some s := by
    rw [SeedAnchoredOneExtraPath.labels,List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_reverse,List.head?_cons]
  obtain ⟨J,xs,hJ,_,hNe,hL,hR,hVertices,hInd⟩ :=
    physical_open_list_eq_indexed_wedge_cone g.toFinset v r s F.labels hLen hN hvN hHead hLast
      (fun w hw=>hKnown _ (hV w hw)) ((Finset.mem_filter.mp (hSeed hRS)).1) hC hSize
  have hFrameSeed : faceEdges T=conePathSeed v xs := by
    rw [faceEdges_eq_of_three hv hr hs hne.1 hne.2.1 hne.2.2,
      conePathSeed,conePathClosure,hL,hR]
    ext e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  refine ⟨J,xs,hJ,hNe,hL,hR,hFrameSeed,hInd,?_⟩
  rw [hVertices]
  change S⊆advance P (faceVerts T) full ∧ Chronology P S full ∧
    extraSnapshot P (conePathCore v xs) S full=∅
  rw [hVertices] at hInd
  exact ⟨hSFull,hCh,hInd ▸ hClean⟩

end
end JSP960.TrueFourCycle

