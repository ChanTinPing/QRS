module

public import CriticalQueryReferenceVisibleDecoder
public import CriticalQueryActualCohortTape
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

inductive ExactBirthEvent (V : Type*) where
  | root (v : V)
  | batch (parent : V) (births : List V) (marks : V→Finset V)

def ExactBirthEvent.vertices : ExactBirthEvent V→Finset V
  | .root v => {v}
  | .batch _ B _ => B.toFinset

def ExactBirthEvent.edges : ExactBirthEvent V→Finset (V×V)
  | .root _ => ∅
  | .batch x B M => decodedBirthPairs x B.toFinset M

def ExactBirthEvent.row : ExactBirthEvent V→Option (V×List V)
  | .root _ => none
  | .batch x B _ => some (x,B)

def exactTapeVertices : List (ExactBirthEvent V)→Finset V
  | [] => ∅
  | e::E => e.vertices∪exactTapeVertices E

def exactTapeEdges : List (ExactBirthEvent V)→Finset (V×V)
  | [] => ∅
  | e::E => e.edges∪exactTapeEdges E

def exactRecordedMarks (G : SimpleGraph V) [DecidableRel G.Adj] (T : LiveState V)
    (born : Finset V) (z : V) : Finset V :=
  if z∈born then hostHits G z (active T.queue).tail.toFinset else ∅

theorem exactRecordedMarks_keep_decoder (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : LiveState V) (x : V) (B : Finset V) :
    decodedBirthPairs x B (exactRecordedMarks G T B)=
      decodedBirthPairs x B (fun z => hostHits G z (active T.queue).tail.toFinset) := by
  ext ab
  rcases ab with ⟨u,v⟩
  simp only [decoded_birth_pair_membership]
  constructor
  · rintro (⟨hu,hv⟩|⟨hv,hu⟩)
    · exact Or.inl ⟨hu,by simpa only [exactRecordedMarks,hu,if_true] using hv⟩
    · exact Or.inr ⟨hv,by simpa only [exactRecordedMarks,hv,if_true] using hu⟩
  · rintro (⟨hu,hv⟩|⟨hv,hu⟩)
    · exact Or.inl ⟨hu,by simpa only [exactRecordedMarks,hu,if_true] using hv⟩
    · exact Or.inr ⟨hv,by simpa only [exactRecordedMarks,hv,if_true] using hu⟩

/-- Exact marks are retained only at a newborn position. The transcript
is not augmented with edges or projected fields on unrelated labels. -/
inductive ExactMarkedRecordedFIFO (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    LiveState V→List (ExactBirthEvent V)→LiveState V→Prop
  | nil (T : LiveState V) : ExactMarkedRecordedFIFO G S T [] T
  | pop (T F : LiveState V) (x : V) (old : List V) (h : T.queue.current=x::old)
      (born : List V) (hn : born.Nodup) (hb : born.toFinset=children G x T.unseen S)
      (tape : List (ExactBirthEvent V))
      (rest : ExactMarkedRecordedFIFO G S (actualPop G T x born) tape F) :
      ExactMarkedRecordedFIFO G S T (.batch x born (exactRecordedMarks G T born.toFinset)::tape) F
  | restart (T F : LiveState V) (x : V) (h : active T.queue=[])
      (hx : x∈S∩T.unseen) (hd : x∉T.processed)
      (tape : List (ExactBirthEvent V))
      (rest : ExactMarkedRecordedFIFO G S (actualRestart T x) tape F) :
      ExactMarkedRecordedFIFO G S T (.root x::tape) F

theorem RecordedFIFO.with_exact_marks (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {ys : List (Observation V)} {tape : List (Option (V×List V))}
    (h : RecordedFIFO G S T ys tape F) :
    ∃ E : List (ExactBirthEvent V), ExactMarkedRecordedFIFO G S T E F ∧ E.map ExactBirthEvent.row=tape := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl⟩
  | pop T F x old ho born hn hb ys tape rest ih =>
    obtain ⟨E,hE,hMap⟩ := ih
    exact ⟨.batch x born _::E,.pop T F x old ho born hn hb E hE,by simp [ExactBirthEvent.row,hMap]⟩
  | restart T F x ho hx hd ys tape rest ih =>
    obtain ⟨E,hE,hMap⟩ := ih
    exact ⟨.root x::E,.restart T F x ho hx hd E hE,by simp [ExactBirthEvent.row,hMap]⟩

theorem ExactMarkedRecordedFIFO.decode (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hTF : NoTriangle G) {T F : LiveState V} {tape : List (ExactBirthEvent V)}
    (h : ExactMarkedRecordedFIFO G S T tape F) (hT : liveInvariant G S T) :
    knownRetained F=knownRetained T∪exactTapeVertices tape ∧
      literalInducedPairs G (knownRetained F)=literalInducedPairs G (knownRetained T)∪exactTapeEdges tape ∧
      liveInvariant G S F ∧ (knownRetained T⊆S → knownRetained F⊆S) := by
  induction h with
  | nil => exact ⟨by simp [exactTapeVertices],by simp [exactTapeEdges],hT,id⟩
  | pop T F x old ho B hN hB E hRest ih =>
    obtain ⟨hV,hE,hLive,hSub⟩ := ih (pop_invariant G S T hT x old ho B hN hB)
    rw [knownRetained_pop G T x old B ho] at hV
    have hE' := true_fifo_pop_exact_marks_decoder G S T hT hTF x old B ho hB
    dsimp only at hE'
    rw [hE',←exactRecordedMarks_keep_decoder] at hE
    refine ⟨by simpa only [exactTapeVertices,ExactBirthEvent.vertices,union_assoc] using hV,
      by simpa only [exactTapeEdges,ExactBirthEvent.edges,union_assoc] using hE,hLive,?_⟩
    intro hKnown
    apply hSub
    rw [knownRetained_pop G T x old B ho,hB]
    exact union_subset hKnown inter_subset_left
  | restart T F x ho hx hd E hRest ih =>
    obtain ⟨hV,hE,hLive,hSub⟩ := ih (restart_invariant G S T hT ho x hx hd)
    rw [true_fifo_restart_no_new_edges G S T hT x hx ho] at hE
    rw [knownRetained_restart T x ho] at hV
    refine ⟨?_,by simpa only [exactTapeEdges,ExactBirthEvent.edges,empty_union] using hE,hLive,?_⟩
    · rw [hV]
      simp only [exactTapeVertices,ExactBirthEvent.vertices]
      ext u
      simp only [mem_insert,mem_union,mem_singleton]
      tauto
    · intro hKnown
      apply hSub
      rw [knownRetained_restart T x ho]
      exact insert_subset (mem_inter.mp hx).1 hKnown

theorem true_fifo_no_cross_at_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (T : LiveState V) (hT : liveInvariant G S T) (he : active T.queue=[]) :
    ∀ a∈knownRetained T,∀ b∈S\knownRetained T,¬G.Adj a b := by
  have hD : knownRetained T=T.processed := by simp [knownRetained,oldActive,he]
  rw [hD]
  intro a ha b hb
  have hbS := (mem_sdiff.mp hb).1
  have hbP := (mem_sdiff.mp hb).2
  have hbU : b∈T.unseen := by
    have hb' := hT.2.2.2.2.2.1 hbS
    simp [oldActive,he,hbP] at hb'
    exact hb'
  exact hT.2.2.2.2.2.2.1 a ha b (mem_inter.mpr ⟨hbS,hbU⟩)

theorem literalInducedPairs_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (S D : Finset V) (hD : D⊆S) (hCut : ∀ a∈D,∀ b∈S\D,¬G.Adj a b) :
    literalInducedPairs G S=literalInducedPairs G D∪literalInducedPairs G (S\D) := by
  ext ab
  rcases ab with ⟨a,b⟩
  simp only [literalInducedPairs,mem_filter,Finset.mem_product,Prod.fst,Prod.snd,mem_union]
  constructor
  · rintro ⟨⟨ha,hb⟩,he⟩
    by_cases haD : a∈D <;> by_cases hbD : b∈D
    · exact Or.inl ⟨⟨haD,hbD⟩,he⟩
    · exact (hCut a haD b (mem_sdiff.mpr ⟨hb,hbD⟩) he).elim
    · exact (hCut b hbD a (mem_sdiff.mpr ⟨ha,haD⟩) he.symm).elim
    · exact Or.inr ⟨⟨mem_sdiff.mpr ⟨ha,haD⟩,mem_sdiff.mpr ⟨hb,hbD⟩⟩,he⟩
  · rintro (⟨⟨ha,hb⟩,he⟩|⟨⟨ha,hb⟩,he⟩)
    · exact ⟨⟨hD ha,hD hb⟩,he⟩
    · exact ⟨⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1⟩,he⟩

/-- For the true terminal graph sampled on S, the exact marked FIFO tape
and the untouched induced subgraph reconstruct the whole labelled graph
at a genuine empty queue. This is deterministic; it claims no law for
recovering marks or labels from coarse marked-count tapes. -/
theorem true_sample_labelled_graph_splice (G : SimpleGraph V) [DecidableRel G.Adj]
    (S P : Finset V) (hSP : S⊆P) (hTF : NoTriangle G) {F : LiveState V}
    {E : List (ExactBirthEvent V)} (hr : ExactMarkedRecordedFIFO G S (initialState P) E F)
    (he : active F.queue=[]) :
    literalInducedPairs G S=exactTapeEdges E∪literalInducedPairs G (S\exactTapeVertices E) := by
  have hI := initial_invariant G P S hSP
  have hB : knownRetained (initialState P)=∅ := by simp [knownRetained,initialState,oldActive,active]
  obtain ⟨hV,hE,hF,hSub⟩ := hr.decode G S hTF hI
  rw [hB,empty_union] at hV
  have hSD : knownRetained F⊆S := hSub (by rw [hB]; exact empty_subset _)
  rw [literalInducedPairs_cut G S (knownRetained F) hSD (true_fifo_no_cross_at_empty G S F hF he),hE,hB,hV]
  simp [literalInducedPairs]

end
end JSP960.CriticalQuery.FixedSample
