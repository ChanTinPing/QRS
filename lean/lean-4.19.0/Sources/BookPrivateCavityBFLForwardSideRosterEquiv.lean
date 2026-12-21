module

public import BookPrivateCavityBFLForwardSideInitCount
public import BookPrivateCavityBFLForwardInitial
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

noncomputable def fullSideLadderRoster {N : ℕ} (t : LadderState) (ht : LadderGood t)
    (I : Finset ℕ) (root : ℕ→Fin N) (g : Graph) :
    Finset (Fin (t.last+1)→Fin N) :=
  restrictedRoster (rootFilteredLadder I t) ht.1 N (root 0) (root 1) g
    (fun u => ∀ i∈I,bflVertex t u i=(root i).val)

noncomputable def sideFull_roster_ladder_equiv {j N : ℕ} (F : ForwardSideFan j)
    (t : LadderState) (ht : LadderGood t) (I : Finset ℕ) (hI : F.RootCompatible I)
    (h0 : 0∈I) (h1 : 1∈I)
    (hCov : I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label = Finset.range (t.last+1))
    (hEdges : forwardCoreTests t I=F.edges)
    (root : ℕ→Fin N) (g : Graph) :
    {f // f∈liveRootedExtensions (sideFullRoster F I root) (sideImageTests F root) g} ≃
      {z // z∈fullSideLadderRoster t ht I root g} := by
  classical
  let T := rootFilteredLadder I t
  have hLabel (i : Fin (j+1)) : F.label i<t.last+1 := Finset.mem_range.mp
    (hCov ▸ Finset.mem_union_right I (Finset.mem_image_of_mem F.label (Finset.mem_univ i)))
  have hBound (i : ℕ) (hi : i∈I) : i<t.last+1 := Finset.mem_range.mp
    (hCov ▸ Finset.mem_union_left ((Finset.univ : Finset (Fin (j+1))).image F.label) hi)
  have hV (u : Fin (T.last+1)→Fin N) (i : ℕ) (hi : i<t.last+1) :
      bflVertex T u i = (u ⟨i,hi⟩).val := by
    change bflVertex t u i = _
    unfold bflVertex
    rw [dite_eq_left hi]
    rfl
  have hV' (u : Fin (t.last+1)→Fin N) (i : ℕ) (hi : i<t.last+1) :
      bflVertex t u i = (u ⟨i,hi⟩).val := by unfold bflVertex; rw [dite_eq_left hi]
  have hTE : T.edges = F.edges := hEdges
  let A := ladderLiveRoster T ht.1 N (root 0) (root 1) g
  let p (u : Fin (t.last+1) → Fin N) := ∀ i ∈ I, bflVertex t u i = (root i).val
  have hMem (u : Fin (t.last+1) → Fin N) :
      u ∈ fullSideLadderRoster t ht I root g ↔ u ∈ A ∧ p u := by
    unfold fullSideLadderRoster restrictedRoster
    exact @Finset.mem_filter (Fin (t.last+1) → Fin N) p (fun u => Classical.propDecidable (p u)) A u
  let Fwd (f : {f // f∈liveRootedExtensions (sideFullRoster F I root) (sideImageTests F root) g}) :
      {z // z∈fullSideLadderRoster t ht I root g} := by
    let z (i : Fin (t.last+1)) := sideAssignment F root f.val i.val
    have hf := Finset.mem_filter.mp f.2
    have hIn := (sideFullRoster_mem_iff F I hI root _).mp hf.1
    have hZ (i : ℕ) (hi : i∈I) : z ⟨i,hBound i hi⟩=root i :=
      sideAssignment_root F I hI root f.val i hi
    have hInj : Function.Injective z := by
      intro a b h
      have hc := congrArg Fin.val h
      change (sideAssignment F root f.val a.val).val=(sideAssignment F root f.val b.val).val at hc
      apply Fin.ext
      exact hIn (hCov.symm ▸ Finset.mem_range.mpr a.2) (hCov.symm ▸ Finset.mem_range.mpr b.2) hc
    refine ⟨z,?_⟩
    apply (hMem z).mpr
    refine ⟨(bflRootedCopies_mem_iff T ht.1 N (root 0) (root 1) g z).mpr
      ⟨hInj,hZ _ h0,hZ _ h1,?_⟩,?_⟩
    · intro ed hed
      rw [hTE] at hed
      have hh := F.edge_endpoints _ hed
      have hi (x : ℕ) (hx : x ∈ F.vertices Finset.univ) : x < t.last+1 := by
        have hsub : F.vertices Finset.univ ⊆ I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label := by
          intro x hx
          rw [ForwardSideFan.vertices] at hx
          rcases Finset.mem_union.mp hx with hR | hF
          · simp only [Finset.mem_insert,Finset.mem_singleton] at hR
            exact Finset.mem_union_left _ (by rcases hR with rfl|rfl|rfl; exacts [hI.1,hI.2.1,hI.2.2.1])
          · exact Finset.mem_union_right _ hF
        exact Finset.mem_range.mp (hCov ▸ hsub hx)
      rw [hV z _ (hi _ hh.1),hV z _ (hi _ hh.2)]
      exact hf.2 _ (Finset.mem_image_of_mem _ hed)
    · intro i hi
      rw [hV' z _ (hBound _ hi),hZ _ hi]
  let Rev (z : {z // z∈fullSideLadderRoster t ht I root g}) :
      {f // f∈liveRootedExtensions (sideFullRoster F I root) (sideImageTests F root) g} := by
    let f (i : Fin (j+1)) := z.val ⟨F.label i,hLabel i⟩
    have hz := (hMem z.val).mp z.2

    have hZ := (bflRootedCopies_mem_iff T ht.1 N (root 0) (root 1) g z.val).mp hz.1
    have heq (i : ℕ) (hi : i<t.last+1) :
        sideAssignment F root f i = z.val ⟨i,hi⟩ := by
      have hzI : i∈I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label := hCov.symm ▸ Finset.mem_range.mpr hi
      rcases Finset.mem_union.mp hzI with h | h
      · rw [sideAssignment_root F I hI root _ _ h]
        apply Fin.ext
        have hh := hz.2 i h
        rw [hV' z.val _ hi] at hh
        exact hh.symm
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact sideAssignment_free F root f i
    refine ⟨f,Finset.mem_filter.mpr ⟨(sideFullRoster_mem_iff F I hI root f).mpr ?_,?_⟩⟩
    · intro a ha b hb hh
      have hac : a<t.last+1 := Finset.mem_range.mp (hCov ▸ ha)
      have hbc : b<t.last+1 := Finset.mem_range.mp (hCov ▸ hb)
      change (sideAssignment F root f a).val=(sideAssignment F root f b).val at hh
      rw [heq a hac,heq b hbc] at hh
      exact congrArg Fin.val (hZ.1 (Fin.ext hh))
    · intro e he
      obtain ⟨ed,hed,rfl⟩ := Finset.mem_image.mp he
      have hh : ed ∈ T.edges := hTE.symm ▸ hed
      have hG := (rootFilteredLadder_good I t ht).2.1 _ hh
      have hBound₂ : ed.2 ≤ t.last := hG.2
      have hf₁ : ed.1<t.last+1 := by have := hG.1.le.trans hBound₂; omega
      have hf₂ : ed.2<t.last+1 := by omega
      have hE := hZ.2.2.2 _ hh
      rw [hV z.val _ hf₁,hV z.val _ hf₂] at hE
      simp only [heq _ hf₁,heq _ hf₂]
      exact hE
  refine ⟨Fwd,Rev,?_,?_⟩
  · intro f
    apply Subtype.ext
    funext i
    exact sideAssignment_free F root f.val i
  · intro z
    apply Subtype.ext
    funext i
    change sideAssignment F root (fun j => z.val ⟨F.label j,hLabel j⟩) i.val = z.val i
    have hM := hCov.symm ▸ (Finset.mem_range.mpr i.2)
    rcases Finset.mem_union.mp hM with h | h
    · rw [sideAssignment_root F I hI root _ _ h]
      apply Fin.ext
      have hz := (hMem z.val).mp z.2

      have hh := hz.2 i.val h
      rw [hV' z.val _ i.2] at hh
      exact hh.symm
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      rw [← hj,sideAssignment_free]
      exact congrArg z.val (Fin.ext hj)

theorem sideFull_roster_ladder_count {j N : ℕ} (F : ForwardSideFan j)
    (t : LadderState) (ht : LadderGood t) (I : Finset ℕ) (hI : F.RootCompatible I)
    (h0 : 0∈I) (h1 : 1∈I)
    (hCov : I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label = Finset.range (t.last+1))
    (hEdges : forwardCoreTests t I=F.edges)
    (root : ℕ→Fin N) (g : Graph) :
    rootedExtCount (sideFullRoster F I root) (sideImageTests F root) g =
      (fullSideLadderRoster t ht I root g).card := by
  classical
  have h := Fintype.card_congr (sideFull_roster_ladder_equiv F t ht I hI h0 h1 hCov hEdges root g)
  rw [Fintype.card_coe,Fintype.card_coe] at h
  unfold rootedExtCount
  exact_mod_cast h

end JSP960.BookPrivateCavity


