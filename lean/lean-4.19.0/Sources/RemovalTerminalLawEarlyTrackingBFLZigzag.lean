import RemovalTerminalLawEarlyTrackingBFLBackward

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

def zigzagLadder : ℕ→LadderState
  | 0 => emptyLadder
  | k+1 => ladderAppend (zigzagLadder k) (some ((zigzagLadder k).last-1))

theorem zigzagLadder_last (k : ℕ) : (zigzagLadder k).last=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [zigzagLadder,ladderAppend,ih]

theorem zigzagLadder_run (k : ℕ) :
    ladderRun emptyLadder (List.replicate k .one)=some (zigzagLadder k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ',ladderRun_append,ih]
    rfl

theorem zigzagLadder_mem (k : ℕ) (e : Edge) :
    e∈(zigzagLadder k).edges ↔
      2≤e.2 ∧ e.2≤k+1 ∧ (e.2=e.1+1 ∨ e.2=e.1+2) := by
  induction k with
  | zero =>
    simp [zigzagLadder,emptyLadder]
    omega
  | succ k ih =>
    obtain ⟨x,y⟩ := e
    simp only [zigzagLadder,ladderAppend,zigzagLadder_last,Finset.mem_insert,Prod.mk.injEq,
      Prod.fst,Prod.snd,Nat.add_sub_cancel,ih]
    omega

def zigzagInternal (k : ℕ) : Finset ℕ := Finset.Icc 2 (k-1)

def zigzagBackwardEdges (k : ℕ) : Finset Edge :=
  (zigzagLadder k).edges.filter (fun e => e.1∈zigzagInternal k ∨ e.2∈zigzagInternal k)

theorem zigzagBackwardEdges_eq_erase (k : ℕ) (hk : 4≤k) :
    zigzagBackwardEdges k=(zigzagLadder k).edges.erase (k,k+1) := by
  ext e
  obtain ⟨x,y⟩ := e
  simp only [zigzagBackwardEdges,zigzagInternal,Finset.mem_filter,Finset.mem_Icc,Finset.mem_erase,
    zigzagLadder_mem,Prod.mk.injEq,Prod.fst,Prod.snd]
  simp only [ne_eq,Prod.mk.injEq]
  omega

theorem zigzagBackwardEdges_card (k : ℕ) (hk : 4≤k) :
    (zigzagBackwardEdges k).card=2*(zigzagInternal k).card+3 := by
  have hlast : (k,k+1)∈(zigzagLadder k).edges := by
    rw [zigzagLadder_mem]
    omega
  have hstep := ladder_count_exponents (zigzagLadder k) (List.replicate k .one) (zigzagLadder_run k)
  have hj : ((List.replicate k LadderLetter.one).filter (·=.escape)) = [] := by
    simp [List.filter_replicate]
  rw [hj,List.length_nil,Nat.add_zero,List.length_replicate] at hstep
  rw [zigzagBackwardEdges_eq_erase k hk,Finset.card_erase_of_mem hlast,hstep.2]
  change 2*k-1=2*(Finset.Icc 2 (k-1)).card+3
  rw [Nat.card_Icc]
  omega

theorem zigzagBackward_degree_four (k : ℕ) (x : ℕ)
    (hx : x∈zigzagInternal k) :
    ladderTestedDegree (zigzagBackwardEdges k) x=4 := by
  have hx' := Finset.mem_Icc.mp hx
  let A : Finset Edge := {(x-2,x),(x-1,x),(x,x+1),(x,x+2)}
  have hA : (zigzagBackwardEdges k).filter (fun e => e.1=x ∨ e.2=x)=A := by
    ext ed
    obtain ⟨u,v⟩ := ed
    simp only [zigzagBackwardEdges,Finset.mem_filter,zigzagLadder_mem,Prod.fst,Prod.snd,A,
      Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    constructor
    · omega
    · intro h
      rcases h with h|h|h|h
      all_goals obtain ⟨rfl,rfl⟩ := h
      · exact ⟨⟨by omega,Or.inr hx⟩,Or.inr rfl⟩
      · exact ⟨⟨by omega,Or.inr hx⟩,Or.inr rfl⟩
      · exact ⟨⟨by omega,Or.inl hx⟩,Or.inl rfl⟩
      · exact ⟨⟨by omega,Or.inl hx⟩,Or.inl rfl⟩
  rw [ladderTestedDegree,hA]
  have hn1 : (x-2,x)∉({(x-1,x),(x,x+1),(x,x+2)} : Finset Edge) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  have hn2 : (x-1,x)∉({(x,x+1),(x,x+2)} : Finset Edge) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  have hn3 : (x,x+1)∉({(x,x+2)} : Finset Edge) := by
    simp only [Finset.mem_singleton,Prod.mk.injEq]
    omega
  rw [show A={(x-2,x),(x-1,x),(x,x+1),(x,x+2)} by rfl,
    Finset.card_insert_of_not_mem hn1,Finset.card_insert_of_not_mem hn2,
    Finset.card_insert_of_not_mem hn3,Finset.card_singleton]

/-- The actual BFL four-root backward balance for the all-one ladder and
adjacent terminal roots. Other escape words and root types are separate. -/
theorem zigzag_backward_adjacent_roots_balanced (k : ℕ) (hk : 4≤k) :
    ∀ W⊆zigzagInternal k,
    (zigzagInternal k).card*(selectedRemaining W (zigzagBackwardEdges k)).card ≤
      (zigzagBackwardEdges k).card*((zigzagInternal k).card-W.card) := by
  have he : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  have hn : LadderIncomingTwo emptyLadder := by simp [LadderIncomingTwo,ladderIncoming,emptyLadder]
  have H := ladderRun_good_count _ _ _ he (zigzagLadder_run k)
  have H' := ladderRun_incoming_two _ _ _ he hn (zigzagLadder_run k)
  apply backward_balance_four_regular (zigzagLadder k) H.1 H' _ _
  · change 2≤(Finset.Icc 2 (k-1)).card
    rw [Nat.card_Icc]
    omega
  · exact Finset.filter_subset _ _
  · exact zigzagBackwardEdges_card k hk
  · exact zigzagBackward_degree_four k

end JSP960.RemovalTerminalLaw
