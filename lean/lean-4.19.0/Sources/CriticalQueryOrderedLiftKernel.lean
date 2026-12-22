module

public import CriticalQueryOrderedCanonicalCursor
public import CriticalQueryLiftedPhysicalSupport
@[expose] public section

/-! The exact one-step law of the ordered cursor. The genuine visible
count remains the actual hypergeometric count. Both kernels attach the
same uniform without-replacement ordered row (or the same true root),
so their fine Hellinger cost is exactly the visible count cost. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def orderedCursorUpdate (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : ℕ) (act : ArrivalAction V) (a : IntegerAction W) : FiniteLaw (OrderedArrival W V) := by
  classical
  exact match act,a with
    | .pop x U _ _, some m =>
      if h : m.val≤(hostHits G x U).card then physicalOrderedChildFiber (hostHits G x U) m h
      else dummy none
    | .root U hU, none => mapLaw (uniformRootLaw U hU) (fun x=>some (.inr x))
    | _,_ => dummy none

def orderedActualCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : ℕ) (act : ArrivalAction V) : FiniteLaw (IntegerAction W) :=
  mapLaw (arrivalLaw G act) (integerArrival W)

def orderedActualStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : ℕ) (act : ArrivalAction V) : FiniteLaw (IntegerAction W×OrderedArrival W V) :=
  join (orderedActualCount G W act) (orderedCursorUpdate G W act)

def orderedPrescribedStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : ℕ) (act : ArrivalAction V) (Q : FiniteLaw (IntegerAction W)) :
    FiniteLaw (IntegerAction W×OrderedArrival W V) :=
  join Q (orderedCursorUpdate G W act)

theorem ordered_physical_erase_update_pop
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (x : V) (U : Finset V)
    (k : ℕ) (hk : k≤U.card) (m : Fin (W+3))
    (hCap : (hostHits G x U).card≤W+2) (hmB : m.val≤(hostHits G x U).card)
    (hmk : m.val≤k) (hR : k-m.val≤(U\hostHits G x U).card) :
    mapLaw (orderedCursorUpdate G W (.pop x U k hk) (some m)) eraseOrderArrival =
      fiberUpdate (integerTaggedArrivalLaw G W (.pop x U k hk)) none (some m) := by
  rw [integer_child_fiber_physical G W x U k hk m hCap hmB hmk hR]
  simp only [orderedCursorUpdate,dite_eq_left hmB]
  exact erase_physical_ordered_child_fiber _ _ _

theorem ordered_fine_hsq_equals_count_hsq
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (act : ArrivalAction V)
    (Q : FiniteLaw (IntegerAction W)) :
    hsq (orderedActualStep G W act) (orderedPrescribedStep G W act Q)=
      hsq (orderedActualCount G W act) Q := by
  exact hsq_common_update _ _ _

def orderedFineCursor (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (h : List (IntegerAction W×OrderedArrival W V)) :=
  orderedCanonicalHistory G T W (h.map Prod.snd)

def orderedTrueKernel (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (h : List (IntegerAction W×OrderedArrival W V)) :=
  orderedActualStep G W (canonicalArrival (orderedFineCursor G T W h))

def orderedLiftKernel (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (h : List (IntegerAction W×OrderedArrival W V)) :=
  orderedPrescribedStep G W (canonicalArrival (orderedFineCursor G T W h)) (L (h.map Prod.fst))

theorem ordered_lift_local_hsq_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W : ℕ) (p a : ℝ) (hp : 0<p) (hp1 : p<1) (ha : 0<a)
    (remaining : List (IntegerAction W)→Option ℕ)
    (h : List (IntegerAction W×OrderedArrival W V)) :
    let L := referenceIntegerKernel p hp.le hp1.le remaining
    hsq (orderedTrueKernel G T W h) (orderedLiftKernel G T W L h)≤
      pairIntegerAllowance G W p a (remaining (h.map Prod.fst)) (canonicalArrival (orderedFineCursor G T W h)) := by
  dsimp only
  rw [orderedTrueKernel,orderedLiftKernel,ordered_fine_hsq_equals_count_hsq]
  exact integer_row_hsq_bound G W p a hp hp1 ha _ _

#print axioms ordered_physical_erase_update_pop
#print axioms ordered_lift_local_hsq_bound
end
end JSP960.CriticalQuery.FixedSample

