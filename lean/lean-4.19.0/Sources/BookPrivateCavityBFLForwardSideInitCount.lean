module

public import BookPrivateCavityBFLForwardSideSubroster
public import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

noncomputable def sideUnoccupied {N : ℕ} (I : Finset ℕ) (root : ℕ→Fin N) : Finset (Fin N) :=
  Finset.univ \ I.image root

noncomputable def sideFullRosterEquiv {j N : ℕ} (F : ForwardSideFan j)
    (I : Finset ℕ) (hI : F.RootCompatible I) (root : ℕ→Fin N)
    (hR : Set.InjOn root I) :
    {f // f∈sideFullRoster F I root} ≃ (Fin (j+1) ↪ sideUnoccupied I root) := by
  classical
  let V := sideUnoccupied I root
  let fwd (f : {f // f∈sideFullRoster F I root}) : Fin (j+1) ↪ V := by
    have h := (sideFullRoster_mem_iff F I hI root f.val).mp f.2
    have hMem (i : Fin (j+1)) : F.label i ∈ I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hFree (i : Fin (j+1)) : f.val i ∈ V := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rintro hOld
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hOld
      have heF : (sideAssignment F root f.val a).val=
          (sideAssignment F root f.val (F.label i)).val := by
        rw [sideAssignment_root F I hI root f.val a ha,sideAssignment_free,he]
      exact hI.2.2.2 i ((h (Finset.mem_union_left _ ha) (hMem i) heF) ▸ ha)
    refine ⟨fun i => ⟨f.val i,hFree i⟩,?_⟩
    intro i i' hi
    have hE := congrArg (fun x : V => x.val.val) hi
    change (f.val i).val = (f.val i').val at hE
    have hE' : (sideAssignment F root f.val (F.label i)).val =
        (sideAssignment F root f.val (F.label i')).val := by simpa only [sideAssignment_free] using hE
    exact F.label.injective (h (hMem i) (hMem i') hE')
  let inv (f : Fin (j+1) ↪ V) : {f // f∈sideFullRoster F I root} := by
    let z (i : Fin (j+1)) := (f i).val
    refine ⟨z,(sideFullRoster_mem_iff F I hI root z).mpr ?_⟩
    intro a ha b hb he
    change (sideAssignment F root z a).val = (sideAssignment F root z b).val at he
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · rw [sideAssignment_root F I hI root z a ha,sideAssignment_root F I hI root z b hb] at he
      exact hR ha hb (Fin.ext he)
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      rw [sideAssignment_root F I hI root z a ha,sideAssignment_free] at he
      have he' : root a = z j := Fin.ext he
      have hMem : z j ∈ I.image root := he' ▸ Finset.mem_image_of_mem root ha
      exact ((Finset.mem_sdiff.mp (f j).2).2 hMem).elim
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      rw [sideAssignment_root F I hI root z b hb,sideAssignment_free] at he
      have he' : root b = z j := Fin.ext he.symm
      have hMem : z j ∈ I.image root := he' ▸ Finset.mem_image_of_mem root hb
      exact ((Finset.mem_sdiff.mp (f j).2).2 hMem).elim
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      simp only [sideAssignment_free] at he
      exact congrArg F.label (f.injective (Subtype.ext (Fin.ext he)))
  exact ⟨fwd,inv,fun _ => Subtype.ext rfl,fun _ => Function.Embedding.ext fun _ => Subtype.ext rfl⟩

/-- At a complete host the exact rooted side core count is a falling
factorial after removing every anchored physical vertex. -/
theorem sideFullRoster_card_descFactorial {j N : ℕ} (F : ForwardSideFan j)
    (I : Finset ℕ) (hI : F.RootCompatible I) (root : ℕ→Fin N)
    (hR : Set.InjOn root I) :
    (sideFullRoster F I root).card = (N-I.card).descFactorial (j+1) := by
  classical
  have h := Fintype.card_congr (sideFullRosterEquiv F I hI root hR)
  rw [Fintype.card_coe,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe] at h
  rw [sideUnoccupied,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
    Finset.card_image_of_injOn hR] at h
  exact h

theorem sideFullRoster_complete_count {j N : ℕ} (F : ForwardSideFan j)
    (I : Finset ℕ) (hI : F.RootCompatible I) (root : ℕ→Fin N)
    (hR : Set.InjOn root I) (g : Graph)
    (hComplete : ∀ e : Edge,e.1<e.2 → e.2<N → e∈g) :
    rootedExtCount (sideFullRoster F I root) (sideImageTests F root) g =
      ((N-I.card).descFactorial (j+1):ℕ) := by
  classical
  unfold rootedExtCount
  have h : liveRootedExtensions (sideFullRoster F I root) (sideImageTests F root) g =
      sideFullRoster F I root := by
    apply Finset.filter_eq_self.mpr
    intro f hf e he
    let pin : Fin (j+1) := 0
    have hf' : f ∈ sidePinnedRoster F root pin (f pin) := by
      rw [sidePinnedRoster_eq_filter]
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,rfl⟩
    have hE := sideImageTests_sorted_bounded F root pin (f pin) f hf' e he
    exact hComplete _ hE.1 hE.2
  rw [h,sideFullRoster_card_descFactorial F I hI root hR]

end JSP960.BookPrivateCavity

