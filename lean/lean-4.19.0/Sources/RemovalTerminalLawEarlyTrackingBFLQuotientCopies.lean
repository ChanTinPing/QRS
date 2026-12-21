module

public import RemovalTerminalLawEarlyTrackingBFLQuotient
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- Edges already closed in the first layer are removed from the later
test family, on the same injective map. No independence is introduced. -/
theorem bfl_layer_live_split (s : LadderState) (R C : Finset ℕ) (N : ℕ)
    (f : Fin (s.last+1)→Fin N) (g : Graph) :
    (∀ ed∈s.edges, canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2)∈g) ↔
    (∀ ed∈selectedInside (R∪C) s.edges,
      canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2)∈g) ∧
    (∀ ed∈bflLayerQuotient s.edges R C,
      canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2)∈g) := by
  classical
  constructor
  · intro H
    exact ⟨fun e he => H e (Finset.mem_filter.mp he).1,
      fun e he => H e (Finset.mem_sdiff.mp he).1⟩
  · rintro ⟨H,K⟩ ed hed
    by_cases H' : ed∈selectedInside (R∪C) s.edges
    · exact H ed H'
    · exact K ed (Finset.mem_sdiff.mpr ⟨hed,H'⟩)

def bflLayerProjection (s : LadderState) (R : Finset ℕ) {N : ℕ}
    (f : Fin (s.last+1)→Fin N) : {j : Fin (s.last+1) // j.val∈R} → Fin N :=
  fun j => f j.1

/-- Fibres fix the actual host labels, not just their image sets. -/
theorem bflLayerProjection_equiv (s : LadderState) (R : Finset ℕ) {N : ℕ}
    (f h : Fin (s.last+1)→Fin N) :
    bflLayerProjection s R f=bflLayerProjection s R h ↔
      ∀ j : Fin (s.last+1),j.val∈R → f j=h j := by
  constructor
  · intro H j hj
    exact congrFun H ⟨j,hj⟩
  · intro H
    funext j
    exact H j.1 j.2

noncomputable def bflFibreRoster (s : LadderState) (R : Finset ℕ) {N : ℕ}
    (A : Finset (Fin (s.last+1)→Fin N)) (f : Fin (s.last+1)→Fin N) :
    Finset (Fin (s.last+1)→Fin N) := by
  classical
  exact A.filter fun h => bflLayerProjection s R h=bflLayerProjection s R f

theorem bfl_outer_pin_fibre (s : LadderState) (y N : ℕ) (rho : ℕ→Fin N)
    (g : Graph) (ed target : Edge)
    (R : Finset ℕ) (he₁ : ed.1∈R) (he₂ : ed.2∈R)
    (f h : Fin (s.last+1)→Fin N) (hp : bflLayerProjection s R f=bflLayerProjection s R h) :
    h∈bflOuterPinnedCopies s y N rho g ed target ↔
      h∈liveRootedExtensions (bflOuterEmbeddingRoster s y N rho) (bflOuterTestEdges s y) g ∧
      canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2)=target := by
  classical
  have H := (bflLayerProjection_equiv s R f h).mp hp
  have h1 (j : ℕ) (hj : j∈R) : bflVertex s f j=bflVertex s h j := by
    unfold bflVertex
    split
    · next hh => exact congrArg Fin.val (H ⟨j,hh⟩ hj)
    · rfl
  simp only [bflOuterPinnedCopies,Finset.mem_filter,h1 _ he₁,h1 _ he₂]

theorem bfl_live_layer_multiplicative (s : LadderState) (R C : Finset ℕ) (N : ℕ)
    (A : Finset (Fin (s.last+1)→Fin N)) (g : Graph)
    (B : Finset ({j : Fin (s.last+1) // j.val∈R∪C}→Fin N)) (L : ℕ)
    (hkeys : ∀ f∈A,
      (∀ e∈selectedInside (R∪C) s.edges,
        canonicalEdge (bflVertex s f e.1) (bflVertex s f e.2)∈g) →
      bflLayerProjection s (R∪C) f∈B)
    (hFibre : ∀ key∈B,
      (A.filter (fun f => bflLayerProjection s (R∪C) f=key ∧
        ∀ e∈bflLayerQuotient s.edges R C,
          canonicalEdge (bflVertex s f e.1) (bflVertex s f e.2)∈g)).card≤L) :
    (liveRootedExtensions A (bflTestEdges s) g).card≤B.card*L := by
  classical
  let W := liveRootedExtensions A (bflTestEdges s) g
  let proj := bflLayerProjection s (R∪C) (N:=N)
  have hOn : Set.MapsTo proj ↑W ↑B := by
    intro f hf
    obtain ⟨hfA,hg⟩ := Finset.mem_filter.mp (show f∈W from hf)
    refine hkeys f hfA ((bfl_layer_live_split s R C N f g).mp ?_).1
    intro e he
    exact hg _ (Finset.mem_image_of_mem _ he)
  change W.card≤B.card*L
  rw [Finset.card_eq_sum_card_fiberwise hOn]
  calc
    _ ≤ ∑ _key∈B,L := by
      apply Finset.sum_le_sum
      intro key hk
      refine (Finset.card_le_card ?_).trans (hFibre key hk)
      intro f hf
      obtain ⟨hf,hp⟩ := Finset.mem_filter.mp hf
      obtain ⟨hfA,hg⟩ := Finset.mem_filter.mp hf
      refine Finset.mem_filter.mpr ⟨hfA,hp,(bfl_layer_live_split s R C N f g).mp ?_ |>.2⟩
      intro e he
      exact hg _ (Finset.mem_image_of_mem _ he)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]

end JSP960.RemovalTerminalLaw
