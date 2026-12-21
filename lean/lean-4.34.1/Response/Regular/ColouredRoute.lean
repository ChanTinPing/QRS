module

public import Response.Regular.SelfShrink
public import Response.Regular.Coloured
@[expose] public section

open Finset Response.ER Response.ER.Warning Response.ER.Warning.Net Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Coloured

variable {W V : Type} [DecidableEq W] [Fintype W] [Fintype V] (src : W → V) (q : W → W)

def route (U : Finset W) (L : ℕ) (i : W) (v : V) :=
  ∃ A ⊆ U, A.card ≤ L ∧ i ∈ A ∧ v ∈ branch src (fun _ _ => True) A q i

omit [Fintype W] in
theorem next_step (turn : Function.Involutive q) {U : Finset W} {L : ℕ} {i : W} {v : V}
    (h : route src q U (L+1) i v) :
    src (q i) = v ∨ ∃ j ∈ sockets src (rest U i (q i)) (src (q i)),
      route src q (rest U i (q i)) L j v := by
  obtain ⟨A,sub,small,m,e⟩ := h
  simp only [branch,↓reduceIte] at e
  have t := SelfClass.cover src (fun _ _ => True) (rest A i (q i)) q turn (src (q i)) e
  rcases mem_insert.mp t with p|r
  · exact Or.inl p.symm
  obtain ⟨j,hj,b⟩ := mem_biUnion.mp r
  have d : rest A i (q i) ⊆ rest U i (q i) := erase_subset_erase _ (erase_subset_erase _ sub)
  have a := (mem_filter.mp hj).1
  refine Or.inr ⟨j,mem_filter.mpr ⟨d a,(mem_filter.mp hj).2⟩,_,d,?_,a,b⟩
  refine (card_le_card (erase_subset (q i) (A.erase i))).trans ?_
  rw [card_erase_of_mem m]
  omega

def loops (L : ℕ) := univ.filter fun i => route src q univ (2*L) i (src i)

def marked (L : ℕ) := loops src q L ∪ (loops src q L).image q

theorem sparse (G : Net W V) (L : ℕ) :
    G.locallySparse (marked G.src G.rev L) L := by
  intro t h dis
  by_contra! less
  let A := t ∪ t.image G.rev
  have cap : A.card ≤ 2*L := (card_union_le _ _).trans (by
    have z := card_image_le (f:=G.rev) (s:=t)
    omega)
  have empty : cyclic G.src (fun _ _ => True) A G.rev = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have r : i ∈ loops G.src G.rev L := mem_filter.mpr
      ⟨mem_univ _,A,subset_univ A,cap,a,b⟩
    rcases mem_union.mp a with m|m
    · exact disjoint_left.mp dis m (mem_union_left _ r)
    obtain ⟨j,jm,rfl⟩ := mem_image.mp m
    exact disjoint_left.mp dis jm (mem_union_right _
      (mem_image.mpr ⟨_,r,G.turn j⟩))
  let b := branch G.src (fun _ _ => True) A G.rev
  obtain ⟨i,hi,maxi⟩ := exists_max_image t (fun i => (b i).card) h.1
  obtain ⟨j,hj,e,d⟩ := h.2 i hi
  have q : i ≠ G.rev j := fun z => d ((G.turn j).symm.trans (congrArg G.rev z.symm))
  exact (shrink G.src _ A G.rev G.turn empty (mem_union_left _ hj)
    (mem_union_left _ hi) trivial trivial e q).not_ge (maxi j hj)

end Response.Regular.Coloured
