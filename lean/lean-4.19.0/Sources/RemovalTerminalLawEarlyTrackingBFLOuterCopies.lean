module

public import RemovalTerminalLawEarlyTrackingBFLOuterAll
public import RemovalTerminalLawEarlyTrackingBFLCopies
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

def bflOuterState (s : LadderState) (y : ℕ) : LadderState :=
  {s with edges := bflOuterEdges s y}

theorem bflOuterState_good (s : LadderState) (hsg : LadderGood s) (y : ℕ) :
    LadderGood (bflOuterState s y) :=
  ⟨hsg.1,fun e he => hsg.2.1 e (Finset.mem_filter.mp he).1,hsg.2.2⟩

noncomputable def bflOuterEmbeddingRoster (s : LadderState) (y N : ℕ)
    (rho : ℕ → Fin N) : Finset (Fin (s.last+1)→Fin N) := by
  classical
  exact Finset.univ.filter fun f => Function.Injective f ∧
    ∀ j, ∀ hj : j<s.last+1, j∈bflOuterRoots s.last y → f ⟨j,hj⟩=rho j

noncomputable def bflOuterTestEdges (s : LadderState) (y : ℕ) {N : ℕ}
    (f : Fin (s.last+1) → Fin N) : Finset Edge :=
  bflTestEdges (bflOuterState s y) f

noncomputable def bflOuterRootedCopies (s : LadderState) (y N : ℕ) (rho : ℕ → Fin N)
    (g : Graph) : ℕ :=
  (liveRootedExtensions (bflOuterEmbeddingRoster s y N rho) (bflOuterTestEdges s y) g).card

theorem bflOuter_live_mem_iff (s : LadderState) (y N : ℕ) (rho : ℕ → Fin N)
    (g : Graph) (f : Fin (s.last+1)→Fin N) :
    f∈liveRootedExtensions (bflOuterEmbeddingRoster s y N rho) (bflOuterTestEdges s y) g ↔
      Function.Injective f ∧ (∀ j, ∀ hj : j<s.last+1, j∈bflOuterRoots s.last y → f ⟨j,hj⟩=rho j) ∧
      ∀ e∈bflOuterEdges s y, canonicalEdge (bflVertex s f e.1) (bflVertex s f e.2)∈g := by
  classical
  simp only [liveRootedExtensions,bflOuterEmbeddingRoster,Finset.mem_filter,
    Finset.mem_univ,true_and]
  have H : (∀ ed∈bflOuterTestEdges s y f, ed∈g) ↔
      ∀ e∈bflOuterEdges s y, canonicalEdge (bflVertex s f e.1) (bflVertex s f e.2)∈g := by
    constructor
    · intro h ed hed
      exact h _ (Finset.mem_image_of_mem _ hed)
    · intro h ed hed
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hed
      exact h e he
  rw [H]
  tauto

theorem bflOuter_live_test_card (s : LadderState) (hsg : LadderGood s)
    (y N : ℕ) (rho : ℕ → Fin N) (g : Graph) (f : Fin (s.last+1)→Fin N)
    (hf : f∈liveRootedExtensions (bflOuterEmbeddingRoster s y N rho) (bflOuterTestEdges s y) g) :
    (bflOuterTestEdges s y f).card=(bflOuterEdges s y).card :=
  bflTestEdges_card (bflOuterState s y) f (bflOuterState_good s hsg y)
    ((bflOuter_live_mem_iff s y N rho g f).mp hf).1

end JSP960.RemovalTerminalLaw
