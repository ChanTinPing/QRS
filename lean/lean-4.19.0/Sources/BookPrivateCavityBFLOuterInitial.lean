module

public import BookPrivateCavityPhysicalCompleteState
public import RemovalTerminalLawEarlyTrackingBFLOuterCopies
public import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants

noncomputable def anchoredEmbeddingEquiv {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (I : Finset X) (r : X→Y) (hr : Set.InjOn r I) :
    {f : X→Y // Function.Injective f ∧ ∀ i∈I, f i=r i} ≃
      ((Finset.univ \ I : Finset X) ↪ (Finset.univ \ I.image r : Finset Y)) := by
  classical
  let V : Finset Y := Finset.univ \ I.image r
  let F : Finset X := Finset.univ \ I
  let fwd (f : {f : X→Y // Function.Injective f ∧ ∀ i∈I, f i=r i}) : F ↪ V :=
    ⟨fun i => ⟨f.1 i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by
      rintro hi
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hi
      have H := f.2.1 ((f.2.2 a ha).trans he)
      exact (Finset.mem_sdiff.mp i.2).2 (H ▸ ha)⟩⟩,
      fun _ _ h => Subtype.ext (f.2.1 (congrArg Subtype.val h))⟩
  let assign (f : F ↪ V) (i : X) : Y :=
    if h : i∈I then r i else (f ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩).val
  let inv (f : F ↪ V) : {f : X→Y // Function.Injective f ∧ ∀ i∈I, f i=r i} := by
    refine ⟨assign f,?_,?_⟩
    · intro i j he
      by_cases hi : i∈I <;> by_cases hj : j∈I
      · exact hr hi hj (by simpa [assign,hi,hj] using he)
      · have h : (f ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩).val ∈ I.image r := by
          have he' : r i = (f ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩).val := by
            simpa [assign,hi,hj] using he
          rw [←he']
          exact Finset.mem_image_of_mem r hi
        exact ((Finset.mem_sdiff.mp (f ⟨j,_⟩).2).2 h).elim
      · have h : (f ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩).val ∈ I.image r := by
          have he' : (f ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩).val = r j := by
            simpa [assign,hi,hj] using he
          rw [he']
          exact Finset.mem_image_of_mem r hj
        exact ((Finset.mem_sdiff.mp (f ⟨i,_⟩).2).2 h).elim
      · have hh : f ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩ =
            f ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩ :=
          Subtype.ext (by simpa [assign,hi,hj] using he)
        exact congrArg Subtype.val (f.injective hh)
    · intro i hi
      simp [assign,hi]
  refine ⟨fwd,inv,?_,?_⟩
  · intro f
    apply Subtype.ext
    funext i
    by_cases hi : i∈I
    · exact (dite_eq_left hi).trans (f.2.2 _ hi).symm
    · exact dite_eq_right hi
  · intro f
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    exact dite_eq_right (Finset.mem_sdiff.mp i.2).2

noncomputable def outerFiniteRoots (s : LadderState) (y : ℕ) : Finset (Fin (s.last+1)) :=
  Finset.univ.filter (fun i => i.val ∈ bflOuterRoots s.last y)

theorem outerFiniteRoot_compl_card (s : LadderState) (y : ℕ) :
    ((Finset.univ : Finset (Fin (s.last+1))) \ outerFiniteRoots s y).card =
      (bflOuterFree s.last y).card := by
  refine Finset.card_bij (fun i _ => i.val) ?_ (fun i _ j _ h => Fin.ext h) ?_
  · intro i hi
    have hh := (Finset.mem_sdiff.mp hi).2
    simp only [outerFiniteRoots,Finset.mem_filter,Finset.mem_univ,true_and] at hh
    exact (bflOuter_label_dichotomy s.last y i.val (by omega : i.val≤s.last)).resolve_left hh
  · intro j hj
    have hRange : j<s.last+1 := by
      have h := (Finset.mem_Ico.mp (Finset.mem_erase.mp hj).2).2
      omega
    refine ⟨⟨j,hRange⟩,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    simp only [outerFiniteRoots,Finset.mem_filter,Finset.mem_univ,true_and]
    exact fun h => Finset.disjoint_left.mp (bflOuter_roots_free_disjoint s.last y) h hj

theorem outerFiniteRoots_card (s : LadderState) (y : ℕ) (hy : 2≤y) (hy' : y<s.last) :
    (outerFiniteRoots s y).card=4 := by
  have H : (outerFiniteRoots s y).image Fin.val = bflOuterRoots s.last y := by
    ext j
    simp only [Finset.mem_image,outerFiniteRoots,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    · intro hj
      have hh : j<s.last+1 := by
        simp only [bflOuterRoots,Finset.mem_insert,Finset.mem_singleton] at hj
        omega
      exact ⟨⟨j,hh⟩,hj,rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective,H]
  simp [bflOuterRoots,Finset.card_insert_of_notMem,show y≠s.last by omega,
    show (1:ℕ)≠y by omega,show (1:ℕ)≠s.last by omega,
    show (0:ℕ)≠y by omega,show (0:ℕ)≠s.last by omega]

theorem outerEmbeddings_card (s : LadderState) (y N : ℕ) (rho : ℕ→Fin N)
    (hy : 2≤y) (hy' : y<s.last) (hr : Set.InjOn rho (bflOuterRoots s.last y)) :
    (bflOuterEmbeddingRoster s y N rho).card=(N-4).descFactorial (bflOuterFree s.last y).card := by
  classical
  let I := outerFiniteRoots s y
  let r : Fin (s.last+1)→Fin N := fun i => rho i.val
  have hr' : Set.InjOn r I := by
    intro i hi j hj h
    apply Fin.ext
    exact hr (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 h
  let E : {f // f∈bflOuterEmbeddingRoster s y N rho} ≃
      {f : Fin (s.last+1)→Fin N // Function.Injective f ∧ ∀ i∈I,f i=r i} := by
    refine Equiv.subtypeEquivRight (fun f => ?_)
    simp only [bflOuterEmbeddingRoster,Finset.mem_filter,Finset.mem_univ,true_and]
    apply and_congr_right
    intro _
    constructor
    · intro h i hi
      exact h _ i.isLt (Finset.mem_filter.mp hi).2
    · intro h j hj hRoot
      exact h ⟨j,hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hRoot⟩)
  have h := Fintype.card_congr (E.trans (anchoredEmbeddingEquiv I r hr'))
  rw [Fintype.card_coe,Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_coe,
    outerFiniteRoot_compl_card,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    Fintype.card_fin,Finset.card_image_of_injOn hr',outerFiniteRoots_card s y hy hy'] at h
  exact h

theorem outerCopies_complete_count (s : LadderState) (hS : LadderGood s)
    (y N : ℕ) (rho : ℕ→Fin N) (hy : 2≤y) (hy' : y<s.last)
    (hr : Set.InjOn rho (bflOuterRoots s.last y)) :
    bflOuterRootedCopies s y N rho (physicalCompleteGraph N) =
      (N-4).descFactorial (bflOuterFree s.last y).card := by
  classical
  rw [←outerEmbeddings_card s y N rho hy hy' hr]
  unfold bflOuterRootedCopies
  congr 1
  ext f
  rw [bflOuter_live_mem_iff]
  simp only [bflOuterEmbeddingRoster, Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · rintro ⟨hI,hA⟩
    refine ⟨hI,hA,?_⟩
    intro e he
    have heS : e∈s.edges := (Finset.mem_filter.mp he).1
    obtain ⟨h12,h2⟩ := hS.2.1 e heS
    let i : Fin (s.last+1) := ⟨e.1,by omega⟩
    let j : Fin (s.last+1) := ⟨e.2,by omega⟩
    have hij : i≠j := fun h => h12.ne (congrArg Fin.val h)
    have hF := physicalCompleteGraph_pair N (f i) (f j) (hI.ne hij)
    simpa only [bflVertex,show e.1<s.last+1 by omega,show e.2<s.last+1 by omega,dite_eq_left] using hF

end JSP960.BookPrivateCavity

