module

public import CriticalQueryStoppedArrival
public import CriticalQueryTrueBirthRecord
@[expose] public section

/-!
# Read the actual hidden-center arrivals from the very same FIFO trace
The input trace is the finite observation path; no additional random
array is coupled when stopped counters are formed.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def fifoArrival : Observation V→Arrival (V:=V)
  | .batch _ born => some (.inl born)
  | .restart v => some (.inr v)

theorem fifoArrival_neighbor_count (G : SimpleGraph V) [DecidableRel G.Adj] (w : V)
    (o : Observation V) :
    arrivalNeighborCount G w (fifoArrival o)=(hostHits G w (observationBirth o)).card := by
  cases o with
  | batch B T =>
    change (T∩neighbors G w).card=(hostHits G w T).card
    apply congrArg Finset.card
    ext z
    simp [neighbors,hostHits]
  | restart x =>
    by_cases h : G.Adj w x <;> simp [arrivalNeighborCount,fifoArrival,observationBirth,hostHits,filter_singleton,h]

variable {Z : Type*}

def pathReadAt : (n : ℕ)→List Z→Path Z n→Fin n→List Z×Z
  | 0,_,_,i => i.elim0
  | n+1,hs,p,i => Fin.cases (hs,p.1) (pathReadAt n (p.1::hs) p.2) i

theorem birthsOnPath_readAt (inc : List Z→Z→ℕ) (n : ℕ)
    (hs : List Z) (tr : Path Z n) (i : Fin n) :
    birthsOnPath inc n hs tr i = inc (pathReadAt n hs tr i).1 (pathReadAt n hs tr i).2 := by
  induction n generalizing hs with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [birthsOnPath,pathReadAt]
    · simpa only [birthsOnPath,pathReadAt,Fin.cases_succ] using ih (tr.1::hs) tr.2 j

theorem trace_birth_count (G : SimpleGraph V) [DecidableRel G.Adj] (w : V)
    (K : ℕ) (hs : List (Arrival (V:=V))) (tr : Path (Arrival (V:=V)) K)
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good]
    (i : Fin K) (o : Observation V) (hSame : (pathReadAt K hs tr i).2=fifoArrival o)
    (hGood : good (pathReadAt K hs tr i).1) :
    birthsOnPath (stoppedArrivals G w good) K hs tr i=(hostHits G w (observationBirth o)).card := by
  rw [birthsOnPath_readAt,hSame,stoppedArrivals,ite_eq_left hGood,fifoArrival_neighbor_count]

#print axioms trace_birth_count
end
end JSP960.CriticalQuery.FixedSample
