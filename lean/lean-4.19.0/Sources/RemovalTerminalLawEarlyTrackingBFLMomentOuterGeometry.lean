module

public import RemovalTerminalLawEarlyTrackingBFLMomentAttachment
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

def bflTypedRoots (s : LadderState) (y : ℕ) : Finset (Fin (s.last+1)) :=
  Finset.univ.filter fun j => j.val∈bflOuterRoots s.last y

def bflEdgePairEmbedding (s : LadderState) :
    (Fin (s.last+1) × Fin (s.last+1)) ↪ Edge :=
  ⟨fun e => (e.1.val,e.2.val), fun _ _ H => Prod.ext
    (Fin.ext (congrArg Prod.fst H)) (Fin.ext (congrArg Prod.snd H))⟩

def bflTypedOuterEdges (s : LadderState) (y : ℕ) : Finset (Fin (s.last+1) × Fin (s.last+1)) :=
  Finset.univ.filter fun e => bflEdgePairEmbedding s e∈bflOuterEdges s y

theorem bflTypedOuterEdges_map (s : LadderState) (hsg : LadderGood s) (y : ℕ) :
    (bflTypedOuterEdges s y).map (bflEdgePairEmbedding s)=bflOuterEdges s y := by
  ext e
  simp only [Finset.mem_map,bflTypedOuterEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp
  · intro he
    have H := hsg.2.1 e (Finset.mem_filter.mp he).1
    refine ⟨(⟨e.1,by omega⟩,⟨e.2,by omega⟩),?_,rfl⟩
    exact he

theorem bflTypedFree_map (s : LadderState) (y : ℕ) :
    (Finset.univ \ bflTypedRoots s y).map Fin.valEmbedding=bflOuterFree s.last y := by
  ext j
  simp only [Finset.mem_map,Finset.mem_sdiff,Finset.mem_univ,bflTypedRoots,
    Finset.mem_filter,true_and,Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i,h,rfl⟩
    rcases bflOuter_label_dichotomy s.last y i.val (by omega) with h'|h'
    · exact (h h').elim
    · exact h'
  · intro h
    have H := Finset.mem_Ico.mp (Finset.mem_erase.mp h).2
    refine ⟨⟨j,by omega⟩,?_,rfl⟩
    exact fun hr => Finset.disjoint_left.mp (bflOuter_roots_free_disjoint _ _) hr h

theorem bflTypedExposed_map (s : LadderState) (hsg : LadderGood s) (y : ℕ)
    (D : Finset (Fin (s.last+1))) :
    (exposedTestEdges (bflTypedOuterEdges s y) (bflTypedRoots s y) D).map (bflEdgePairEmbedding s) =
      selectedInside (bflOuterRoots s.last y∪D.map Fin.valEmbedding) (bflOuterEdges s y) := by
  have H (i : Fin (s.last+1)) :
      i∈bflTypedRoots s y∪D ↔ i.val∈bflOuterRoots s.last y∪D.map Fin.valEmbedding := by
    simp only [Finset.mem_union,bflTypedRoots,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_map,Fin.valEmbedding_apply]
    constructor
    · rintro (h|h)
      · exact Or.inl h
      · exact Or.inr ⟨i,h,rfl⟩
    · rintro (h|⟨j,h,hij⟩)
      · exact Or.inl h
      · exact Or.inr (Fin.ext hij ▸ h)
  ext e
  constructor
  · intro he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨hpE,h₁,h₂⟩ := Finset.mem_filter.mp hp
    have hpe := (Finset.mem_filter.mp hpE).2
    exact Finset.mem_filter.mpr ⟨hpe,(H _).mp h₁,(H _).mp h₂⟩
  · intro he
    obtain ⟨heE,h₁,h₂⟩ := Finset.mem_filter.mp he
    have heMap : e∈(bflTypedOuterEdges s y).map (bflEdgePairEmbedding s) := by
      rwa [bflTypedOuterEdges_map s hsg y]
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp heMap
    exact Finset.mem_map.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,(H _).mpr h₁,(H _).mpr h₂⟩,rfl⟩

theorem bflTypedOuter_balanced (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (s : LadderState) (ht : ladderRun emptyLadder w=some s) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w) (y : ℕ) (hy : (y,s.last)∈s.edges)
    (hye : w[y-1]?≠some .escape) (D : Finset (Fin (s.last+1)))
    (hD : D⊆Finset.univ \ bflTypedRoots s y) :
    (Finset.univ \ bflTypedRoots s y).card*
      (exposedTestEdges (bflTypedOuterEdges s y) (bflTypedRoots s y) D).card≤
      (bflTypedOuterEdges s y).card*D.card := by
  have h0 : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  have hs := (ladderRun_good_count _ _ _ h0 ht).1
  have hDM : D.map Fin.valEmbedding⊆bflOuterFree s.last y := by
    rw [←bflTypedFree_map s y]
    exact Finset.map_subset_map.mpr hD
  have H := bfl_outer_backward_balanced M hM w s ht hB hmax y hy hye _ hDM
  rw [←bflTypedFree_map s y,←bflTypedExposed_map s hs y D,←bflTypedOuterEdges_map s hs y] at H
  simpa only [Finset.card_map] using H

def bflTypedImage {s : LadderState} {N : ℕ} (f : Fin (s.last+1)→Fin N)
    (e : Fin (s.last+1) × Fin (s.last+1)) : Edge :=
  canonicalEdge (f e.1).val (f e.2).val

theorem bflTypedImage_outer_eq (s : LadderState) (hs : LadderGood s) (y N : ℕ)
    (f : Fin (s.last+1)→Fin N) :
    (bflTypedOuterEdges s y).image (bflTypedImage f)=bflOuterTestEdges s y f := by
  classical
  have h (e : Fin (s.last+1) × Fin (s.last+1)) :
      bflTypedImage f e=canonicalEdge (bflVertex s f (bflEdgePairEmbedding s e).1)
        (bflVertex s f (bflEdgePairEmbedding s e).2) := by
    have hV (i : Fin (s.last+1)) : bflVertex s f i.val = (f i).val := by
      rw [bflVertex,dite_eq_left i.isLt]
    exact congrArg₂ canonicalEdge (hV e.1).symm (hV e.2).symm
  unfold bflOuterTestEdges bflTestEdges
  change _=(bflOuterEdges s y).image _
  rw [←bflTypedOuterEdges_map s hs y,Finset.map_eq_image,Finset.image_image]
  exact Finset.image_congr (fun e _ => h e)

theorem bflTypedImage_injective_edges (s : LadderState) (hs : LadderGood s) (y N : ℕ)
    (f : Fin (s.last+1)→Fin N) (hf : Function.Injective f) :
    Set.InjOn (bflTypedImage f) ↑(bflTypedOuterEdges s y) := by
  classical
  apply Finset.card_image_iff.mp
  rw [bflTypedImage_outer_eq s hs y N f]
  have HC := congrArg Finset.card (bflTypedOuterEdges_map s hs y)
  rw [Finset.card_map] at HC
  exact (bflTestEdges_card (bflOuterState s y) f (bflOuterState_good s hs y) hf).trans HC.symm

end JSP960.RemovalTerminalLaw
