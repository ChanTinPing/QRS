module

public import CriticalQueryPhysicalPairReplayLive
@[expose] public section

/-! Global numerical replay invariant. Its queue meaning is the literal
ordered FIFO, its fresh set is the complement of queried neighborhoods
and forced roots, and its quota has only spent the scheduled count cap. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

structure PairReplayLedger
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ) (d : V)
    (r cap : ℕ) (h : List (IntegerAction W×OrderedArrival W V)) : Prop where
  aligned : physicalCountOrdinalAligned G T W d h
  live : let C := orderedFineCursor G T W h
    liveInvariant G (knownRetained C.state) C.state
  unseen : let C := orderedFineCursor G T W h
    C.state.unseen=actualUnseen G univ C.state.processed C.state.roots
  proc : (orderedFineCursor G T W h).state.processed.card≤h.length
  roots : (orderedFineCursor G T W h).state.roots.card≤h.length
  quotaUpper : (orderedFineCursor G T W h).quota≤r
  quotaLower : r≤(orderedFineCursor G T W h).quota+h.length*(cap+1)

def ordinalCountActionGood {W : ℕ} (C : AbstractOrdinalFIFO) (cap : ℕ) : IntegerAction W→Prop
  | none => C.queue=[]
  | some m => C.queue≠[] ∧ m.val≤cap

theorem pair_replay_initial_full_host
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
    (d : V) (r cap : ℕ) (hr : r≤(univ : Finset V).card) :
    PairReplayLedger G (initCanonical univ r hr) W d r cap [] := by
  constructor
  · simp [physicalCountOrdinalAligned,ordinalFromCounts,chronologicalOrderedBirths,orderedFineCursor,
      orderedCanonicalHistory,initCanonical,initialState,active]
  · exact initial_invariant G _ _ (subset_univ _)
  · simp [orderedFineCursor,orderedCanonicalHistory,initCanonical,initialState,actualUnseen,neighborUnion]
  · simp [orderedFineCursor,orderedCanonicalHistory,initCanonical,initialState]
  · simp [orderedFineCursor,orderedCanonicalHistory,initCanonical,initialState]
  · rfl
  · simp [orderedFineCursor,orderedCanonicalHistory,initCanonical]

theorem pair_replay_ledger_forces_feasible
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (d : V) (r cap K Δ B : ℕ) (D : ℝ)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W)
    (hL : PairReplayLedger G T W d r cap h)
    (hGood : ordinalCountActionGood (ordinalFromCounts (h.map Prod.fst)) cap a)
    (hLen : h.length<K)
    (hBudget : K*(cap+1)≤r)
    (hB : ∀ x y,x≠y→codegreeOff G x y≤(B:ℝ))
    (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hDeg : ∀ x,cap+K*B+K≤(neighbors G x).card)
    (hD : ∀ x,D≤((neighbors G x).card:ℝ))
    (hHost : r+(K*Δ+K)+Δ≤Fintype.card V) :
    ordinalCountFeasible G (orderedFineCursor G T W h) a D ((K*B+K:ℕ):ℝ) := by
  let C := orderedFineCursor G T W h
  let H := ordinalFromCounts (h.map Prod.fst)
  have hQ : H.queue.map (fun i=>(chronologicalOrderedBirths h).getD i d)=active C.state.queue :=
    hL.aligned.2
  have hQ0 : h.length*(cap+1)+(cap+1)≤r := by
    have Q := Nat.mul_le_mul_right (cap+1) (Nat.succ_le_of_lt hLen)
    rw [Nat.succ_mul] at Q
    exact Q.trans hBudget
  have hQuota : cap+1≤C.quota := by
    have hh : r≤C.quota+h.length*(cap+1) := hL.quotaLower
    omega
  cases a with
  | none =>
    have hE : H.queue=[] := hGood
    rw [hE,List.map_nil] at hQ
    have hh : C.state.queue.current=[] := (List.append_eq_nil_iff.mp hQ.symm).1
    change ordinalCountFeasible G C none D _
    simp only [ordinalCountFeasible,hh]
    omega
  | some m =>
    obtain ⟨hNe,hm⟩:=hGood
    have hPhys : C.state.queue.current≠[] := by
      intro hh
      have hNext : C.state.queue.next=[] := hL.live.2.2.2.2.2.2.2 hh
      have ht : active C.state.queue=[] := by simp [active,hh,hNext]
      exact hNe (List.map_eq_nil_iff.mp (hQ.trans ht))
    obtain ⟨x,xs,hx⟩:=List.exists_cons_of_ne_nil hPhys
    have hxQ : x∈oldActive C.state := by simp [oldActive,active,hx]
    have hx' : x∉C.state.processed := fun hh=>disjoint_left.mp hL.live.2.2.2.1 hxQ hh
    exact deterministic_host_pop_numeric_room G C W x xs hx hx' hL.unseen m B Δ cap K K r D
      hB hΔ (hL.proc.trans hLen.le) (hL.roots.trans hLen.le) hm (Nat.le_of_succ_le hQuota)
      hL.quotaUpper (hDeg x) (hD x) hHost

#print axioms pair_replay_ledger_forces_feasible
end
end JSP960.CriticalQuery.FixedSample
