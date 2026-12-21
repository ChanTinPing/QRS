module

public import CriticalQueryActualLateOrderedActualRecorder
@[expose] public section

/-!
# Exact finite graph reconstruction at a genuine empty ordered FIFO queue

The sample-first path uses one fixed retained set throughout. The remainder
in the splice is the same sample intersected with the terminal unseen pool,
not a resampled graph. The joint sample/posterior theorem gives its law.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
def orderedExactRecording (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) :
    (n : ℕ)→CanonicalCursor V→Path (IntegerAction W×OrderedArrival W V) n→List (ExactBirthEvent V)
  | 0,_,_=>[]
  | n+1,T,w=>(orderedExactPhysicalEvent G T W w.1.2).toList ++
    orderedExactRecording G W n (orderedCanonicalAdvance G W T w.1.2) w.2

theorem ordered_sample_true_recorded (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (W n : ℕ) (T : CanonicalCursor V) (hI : liveInvariant G S T.state)
    (hK : T.quota=(S∩T.state.unseen).card)
    (hCap : ∀ x,(hostHits G x T.state.unseen).card≤W+2)
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hw : 0<(orderedSampleTape G W S n T).mass w) :
    let E := orderedForwardCursor G W n T w
    ExactMarkedRecordedFIFO G S T.state (orderedExactRecording G W n T w) E.state ∧
      liveInvariant G S E.state ∧ E.quota=(S∩E.state.unseen).card := by
  induction n generalizing T with
  | zero => exact ⟨.nil _,hI,hK⟩
  | succ n ih =>
    obtain ⟨a,w⟩:=w
    let N := orderedCanonicalAdvance G W T a.2
    let h := trueOrderedSampleRow G W T S
    let g := orderedSampleTape G W S n N
    change 0<h.mass a*g.mass w at hw
    obtain ⟨hF,hIN,hKN⟩:=ordered_sample_supported_true_physical_step G S T W hI hK hCap a
      (pos_of_mul_pos_left hw (g.nonneg _))
    have hU : N.state.unseen⊆T.state.unseen := ordered_advance_unseen_subset G T W a.2
    have hCapN (x : V) : (hostHits G x N.state.unseen).card≤W+2 :=
      (card_le_card (filter_subset_filter _ hU)).trans (hCap x)
    obtain ⟨hR,hE,hQ⟩:=ih N hIN hKN hCapN w (pos_of_mul_pos_right hw (h.nonneg _))
    exact ⟨exact_marked_FIFO_append G S hF hR,hE,hQ⟩

omit [Fintype V] in
theorem retained_sdiff_known_eq_unseen_at_empty (G : SimpleGraph V) (S : Finset V)
    (T : LiveState V) (hI : liveInvariant G S T) (he : active T.queue=[]) :
    S\knownRetained T=S∩T.unseen := by
  have hD : knownRetained T=T.processed := by simp [knownRetained,oldActive,he]
  rw [hD]
  ext x
  simp only [mem_sdiff,mem_inter]
  constructor
  · rintro ⟨hS,hP⟩
    have hC := hI.2.2.2.2.2.1 hS
    have hU : x∈T.unseen := by simpa [oldActive,he,hP] using hC
    exact ⟨hS,hU⟩
  · rintro ⟨hS,hU⟩
    exact ⟨hS,fun hP=>disjoint_left.mp hI.2.2.2.2.1 hP hU⟩

/-- The whole graph at a literal empty queue is determined by the exact
physical prefix and the induced subgraph of the *same* residual sample. -/
theorem ordered_sample_true_graph_splice (G : SimpleGraph V) [DecidableRel G.Adj]
    (P S : Finset V) (r W n : ℕ) (hr : r≤P.card) (hS : S∈P.powersetCard r)
    (hTF : NoTriangle G) (hCap : ∀ x,(hostHits G x P).card≤W+2)
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hw : 0<(orderedSampleTape G W S n (initCanonical P r hr)).mass w)
    (he : active (orderedForwardCursor G W n (initCanonical P r hr) w).state.queue=[]) :
    let T := initCanonical P r hr
    let F := orderedForwardCursor G W n T w
    let tape := orderedExactRecording G W n T w
    literalInducedPairs G S=exactTapeEdges tape∪literalInducedPairs G (S∩F.state.unseen) := by
  let T := initCanonical P r hr
  let F := orderedForwardCursor G W n T w
  have hSP := (mem_powersetCard.mp hS).1
  have hI : liveInvariant G S T.state := initial_invariant G P S hSP
  have hQ : T.quota=(S∩T.state.unseen).card := by
    change r=(S∩P).card
    rw [inter_eq_left.mpr hSP,(mem_powersetCard.mp hS).2]
  obtain ⟨hR,hL,_⟩:=ordered_sample_true_recorded G S W n T hI hQ hCap w hw
  have hKnown := (hR.decode G S hTF hI).1
  have hZ : knownRetained T.state=∅ := by simp [T,initCanonical,knownRetained,initialState,oldActive,active]
  rw [hZ,empty_union] at hKnown
  have hSp := true_sample_labelled_graph_splice G S P hSP hTF hR he
  rw [←hKnown,retained_sdiff_known_eq_unseen_at_empty G S F.state hL he] at hSp
  exact hSp

#print axioms ordered_sample_true_recorded
#print axioms ordered_sample_true_graph_splice
end
end JSP960.CriticalQuery.FixedSample
