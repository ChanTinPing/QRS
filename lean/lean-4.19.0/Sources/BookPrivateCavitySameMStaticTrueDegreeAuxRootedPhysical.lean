module

public import BookPrivateCavitySameMStaticTrueDegreeAuxInjectiveRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

def degreeAuxFill {v N : ℕ} (f : Fin (v+1)→Fin N) (i : ℕ) : ℕ :=
  if h : i<v+1 then (f ⟨i,h⟩).val else N+i

theorem degree_aux_fill_injective {v N : ℕ} {f : Fin (v+1)→Fin N}
    (hf : Function.Injective f) : Function.Injective (degreeAuxFill f) := by
  intro i j he
  unfold degreeAuxFill at he
  by_cases hi : i<v+1 <;> by_cases hj : j<v+1
  · simp only [dite_eq_left hi,dite_eq_left hj] at he
    exact congrArg Fin.val (hf (Fin.ext he))
  · simp only [dite_eq_left hi,dite_eq_right hj] at he
    have hh := (f ⟨i,hi⟩).isLt
    omega
  · simp only [dite_eq_right hi,dite_eq_left hj] at he
    have hh := (f ⟨j,hj⟩).isLt
    omega
  · simp only [dite_eq_right hi,dite_eq_right hj] at he
    omega

def degreeAuxPhysicalMotif {v N : ℕ} (E : Finset (ℕ×ℕ)) (f : Fin (v+1)→Fin N) : Finset Edge :=
  degreeAuxPaint E (degreeAuxFill f)

theorem degree_aux_physical_motif_complete {v N : ℕ} (E : Finset (ℕ×ℕ))
    (hOrd : ∀ e∈E,e.1<e.2 ∧ e.2<v+1) (f : Fin (v+1)→Fin N)
    (hf : Function.Injective f) :
    degreeAuxPhysicalMotif E f⊆(physicalCompleteGraph N).toFinset ∧
      (degreeAuxPhysicalMotif E f).card=E.card := by
  refine ⟨?_,degree_aux_paint_card E _ (degree_aux_fill_injective hf) (fun e he=>(hOrd e he).1)⟩
  intro e he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp he
  obtain ⟨ho,hr⟩ := hOrd b hb
  have hl := ho.trans hr
  exact List.mem_toFinset.mpr (by
    simpa only [degreeAuxFill,dite_eq_left hl,dite_eq_left hr] using
      physicalCompleteGraph_pair N (f ⟨b.1,hl⟩) (f ⟨b.2,hr⟩)
        (fun he=>ho.ne (congrArg Fin.val (hf he))))

theorem degree_aux_physical_motif_overlap {v N : ℕ} (E X : Finset (ℕ×ℕ))
    (hOrd : ∀ e∈E∪X,e.1<e.2 ∧ e.2<v+1)
    (hPar : ∀ j,(degreeAuxIncoming E j).card≤2) (hX : X.card≤1)
    (f g : Fin (v+1)→Fin N) :
    let W := (univ : Finset (Fin (v+1))).image f
    let T := degreeAuxMatchedLabels (0 : Fin (v+1)) W g
    (degreeAuxPhysicalMotif (E∪X) f∩degreeAuxPhysicalMotif (E∪X) g).card≤2*T.card ∧ T.card≤v := by
  intro W T
  let fe (n : ℕ) := degreeAuxFill f n
  let ge (n : ℕ) := degreeAuxFill g n
  let V := W.map Fin.valEmbedding
  let S := insert 0 (T.map Fin.valEmbedding)
  have hzero : 0∉T.map Fin.valEmbedding := by
    intro ht
    obtain ⟨i,hi,hei⟩ := mem_map.mp ht
    exact (mem_erase.mp (mem_filter.mp hi).1).1 (Fin.ext hei)
  have hSCard : S.card-1=T.card := by
    simp [S,card_insert_of_notMem hzero]
  have hHit (i : ℕ) (hi : i<v+1) (h : ge i∈V) : i∈S := by
    by_cases h0 : i=0
    · subst i; simp [S]
    · have hVal : g ⟨i,hi⟩∈W := by
        obtain ⟨y,hy,hey⟩ := mem_map.mp h
        have he : y=g ⟨i,hi⟩ := Fin.ext (by simpa [ge,degreeAuxFill,Nat.lt_succ_iff.mp hi] using! hey)
        exact he ▸ hy
      apply mem_insert_of_mem
      refine mem_map.mpr ⟨⟨i,hi⟩,?_,rfl⟩
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun hh=>h0 (congrArg Fin.val hh),mem_univ _⟩,hVal⟩
  have hOld (i : ℕ) (hi : i<v+1) : fe i∈V := by
    refine mem_map.mpr ⟨f ⟨i,hi⟩,mem_image_of_mem _ (mem_univ _),?_⟩
    simp [fe,degreeAuxFill,Nat.lt_succ_iff.mp hi]
  refine ⟨?_,?_⟩
  · have hh := degree_aux_rooted_image_overlap E X (E∪X) S V fe ge (mem_insert_self _ _)
      (fun e he=>(hOrd e (mem_union_left _ he)).1) (fun e he=>(hOrd e (mem_union_right _ he)).1)
      hPar hX (fun e he=>⟨hOld _ ((hOrd e he).1.trans (hOrd e he).2),hOld _ (hOrd e he).2⟩)
      (fun e he=>⟨hHit _ ((hOrd e he).1.trans (hOrd e he).2),hHit _ (hOrd e he).2⟩)
    rw [hSCard] at hh
    exact hh
  · have hh := card_filter_le (univ.erase (0 : Fin (v+1))) (fun i=>g i∈W)
    simpa only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.add_sub_cancel] using! hh
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
