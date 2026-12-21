module

public import CriticalQueryProcessedPoissonEquation
public import CriticalQueryTrueTimestamp
public import CriticalQueryClippedQueueRates
@[expose] public section

/-!
# Real FIFO processed-history signed column telescope
The Poisson equation is evaluated on the actual queue and the actual
birth subsets. The scalar signed total is precisely over the set of
processed parents, even with interspersed forced-root insertions.
-/
namespace JSP960.CriticalQuery.FixedSample.TrueChronology
open Finset FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
variable (C : TrueChronology G P S K)

def tallyMove (x0 : V) (f : V→ℝ) (i : ℕ) : ℝ :=
  if i∈C.popIndices then f (C.parent x0 i) else 0

def tallyPotentialError (x0 : V) (p : ℝ) (f : V→ℝ) (s i : ℕ) : ℝ :=
  let g := finitePotential G p f s
  if i∈C.popIndices then (∑ x∈C.births i,g x)-hostStep G p g (C.parent x0 i) else 0

def tallyRootInjection (p : ℝ) (f : V→ℝ) (s i : ℕ) : ℝ :=
  if i∈C.popIndices then 0 else ∑ x∈C.births i,finitePotential G p f s x

def tallyResid (x0 : V) (p : ℝ) (f : V→ℝ) (s i : ℕ) : ℝ :=
  if i∈C.popIndices then (hostStep G p)^[s] f (C.parent x0 i) else 0

omit [Fintype V] in
theorem tally_processed_sum (hS : S⊆P) (x0 : V) (f : V→ℝ) (n : ℕ) (hn : n≤K) :
    (∑ i∈range n,C.tallyMove x0 f i)=∑ z∈(C.state n).processed,f z := by
  have hStep {T U : LiveState V} {o : Observation V} (h : TrueBFSStep G S T o U)
      (hT : liveInvariant G S T) :
      (∑ z∈U.processed,f z) = (∑ z∈T.processed,f z)+
        if active T.queue≠[] then f ((active T.queue).headD x0) else 0 := by
    cases h with
    | pop x old hQ born hn hb =>
      have he : active T.queue=x::(old++T.queue.next) := by simp [active,hQ]
      have hd : x∉T.processed :=
        fun hx=>disjoint_left.mp hT.2.2.2.1
          (List.mem_toFinset.mpr (by simp [he])) hx
      simp [actualPop,sum_insert hd,he,add_comm]
    | restart x hQ hx hd => simp [hQ,actualRestart]
  induction n with
  | zero => simp [C.initial,initialState]
  | succ n ih =>
    have hn' : n<K := Nat.lt_of_succ_le hn
    rw [sum_range_succ,ih hn'.le,hStep (C.transitions n hn') (C.invariant hS n hn'.le)]
    simp [tallyMove,popIndices,hn',parent]

theorem actual_tally_step (x0 : V) (p : ℝ) (f : V→ℝ) (s i : ℕ) (hi : i<K) :
    let g := finitePotential G p f s
    queueWeight g (C.state (i+1))-queueWeight g (C.state i)=
      C.tallyPotentialError x0 p f s i-C.tallyMove x0 f i+
         C.tallyResid x0 p f s i+C.tallyRootInjection p f s i := by
  let g := finitePotential G p f s
  have hStep {T U : LiveState V} {o : Observation V} (h : TrueBFSStep G S T o U) :
      queueWeight g U-queueWeight g T =
      if active T.queue≠[] then
        ((∑ z∈observationBirth o,g z)-hostStep G p g ((active T.queue).headD x0)) -
          f ((active T.queue).headD x0) +(hostStep G p)^[s] f ((active T.queue).headD x0)
      else ∑ z∈observationBirth o,g z := by
    cases h with
    | pop x old hQ born hn hb =>
      have he : active T.queue=x::(old++T.queue.next) := by simp [active,hQ]
      have ht := queueWeight_potential_pop G p f s T x old born hQ
      dsimp only at ht
      rw [fifo_weight_finset g born hn] at ht
      simpa [he,observationBirth,g] using ht
    | restart x hQ hx hd =>
      rw [show queueWeight g (actualRestart T x)=g x from queueWeight_restart g T x]
      simp [queueWeight,hQ,observationBirth,weight]
  dsimp only
  have hh := hStep (C.transitions i hi)
  by_cases hQ : active (C.state i).queue=[]
  · simpa [hQ,tallyMove,tallyPotentialError,tallyResid,tallyRootInjection,popIndices,hi,births,g] using hh
  · simpa [hQ,tallyMove,tallyPotentialError,tallyResid,tallyRootInjection,popIndices,hi,births,parent,g] using hh

theorem signed_processed_codegree_from_actual_budget (hS : S⊆P) (x0 : V) (p : ℝ) (f : V→ℝ)
    (s n : ℕ) (hn : n≤K) (E Q R J : ℝ)
    (hE : |∑ i∈range n,C.tallyPotentialError x0 p f s i|≤E)
    (hQ : |queueWeight (finitePotential G p f s) (C.state 0)-
            queueWeight (finitePotential G p f s) (C.state n)|≤Q)
    (hR : |∑ i∈range n,C.tallyResid x0 p f s i|≤R)
    (hJ : |∑ i∈range n,C.tallyRootInjection p f s i|≤J) :
    |∑ z∈(C.state n).processed,f z|≤Q+E+R+J := by
  rw [← C.tally_processed_sum hS x0 f n hn]
  exact processed_tally_abs (fun i=>queueWeight (finitePotential G p f s) (C.state i))
    (C.tallyMove x0 f) (C.tallyPotentialError x0 p f s) (C.tallyRootInjection p f s)
    (C.tallyResid x0 p f s) n
    (fun i hi=>C.actual_tally_step x0 p f s i (hi.trans_le hn))
    E Q J R hE hQ hJ hR

#print axioms signed_processed_codegree_from_actual_budget
end
end JSP960.CriticalQuery.FixedSample.TrueChronology
