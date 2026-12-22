module

public import CriticalQueryOrderedCountDisintegration
public import CriticalQueryOrderedBatchPotential
public import CriticalQueryPhysicalConnectorSteps
@[expose] public section

/-! A birth-microstep ledger turns into an actual fixed-count ordered
FIFO ledger. No independence is asserted between macro rows, and the
continuation is adapted to realized prefix labels. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem physical_ordered_pop_batch_pushes_micro_potential
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (act : ArrivalAction V)
    (a : IntegerAction W) (F : OrderedArrival W V→ℝ) (initial : ℝ)
    (Φ : Finset V→List V→ℝ)
    (hMicro : ∀ (B : Finset V) (hB : B.Nonempty) (hist : List V),
      pathMean (uniformRootLaw B hB) (fun x=>Φ (B.erase x) (x::hist))≤Φ B hist)
    (hMacro : match act,a with
      | .pop x U _ _, some m =>
        let B := hostHits G x U
        ∀ _hB : m.val≤B.card,
          Φ B []≤ initial ∧
          ∀ w : Path (Option V) m.val,F (orderedChildPayload m w)≤
            Φ (B\drawnOrderFinset m.val w) (drawnOrderList m.val w).reverse
      | _,_ => True)
    (hOther : (¬ ∃ (x : V) (U : Finset V) (k : ℕ) (hk : k≤U.card) (m : Fin (W+3)),
      act=.pop x U k hk ∧ a=some m ∧ m.val≤(hostHits G x U).card) →
      pathMean (orderedCursorUpdate G W act a) F≤ initial) :
    pathMean (orderedCursorUpdate G W act a) F≤ initial := by
  classical
  by_cases h : ∃ (x : V) (U : Finset V) (k : ℕ) (hk : k≤U.card) (m : Fin (W+3)),
      act=.pop x U k hk ∧ a=some m ∧ m.val≤(hostHits G x U).card
  · obtain ⟨x,U,k,hk,m,rfl,rfl,hm⟩:=h
    let B := hostHits G x U
    have hh : Φ B []≤ initial ∧
        ∀ w : Path (Option V) m.val,F (orderedChildPayload m w)≤
          Φ (B\drawnOrderFinset m.val w) (drawnOrderList m.val w).reverse := hMacro hm
    simp only [orderedCursorUpdate,dite_eq_left hm]
    unfold physicalOrderedChildFiber
    rw [pathMean_mapLaw]
    have hBound := physical_ordered_batch_potential Φ hMicro m.val B hm []
    simp only [List.append_nil] at hBound
    unfold pathMean at hBound ⊢
    exact ((sum_le_sum (fun w _=>mul_le_mul_of_nonneg_left (hh.2 w)
      ((trueUniformOrderedDraw m.val B hm).nonneg w))).trans hBound).trans hh.1
  · exact hOther h

theorem physical_fixed_count_terminal_potential
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W : ℕ) (F : List (IntegerAction W×OrderedArrival W V)→ℝ)
    (hStep : ∀ h a, pathMean (orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a)
      (fun y=>F ((a,y)::h))≤F h)
    (n : ℕ) (a : Path (IntegerAction W) n) (h : List (IntegerAction W×OrderedArrival W V)) :
    pathMean (orderedFixedReferenceCounts G T W n h a)
      (fun z=>F (finalHistory n h (zipCountLabels n a z)))≤F h := by
  induction n generalizing h with
  | zero =>
    change pathMean (nilLaw : FiniteLaw PUnit.{1}) (fun _=>F h)≤F h
    simp [pathMean,nilLaw]
  | succ n ih =>
    obtain ⟨a,as⟩:=a
    let Q := orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a
    change pathMean (join Q (fun y=>orderedFixedReferenceCounts G T W n ((a,y)::h) as))
      (fun z=>F (finalHistory n ((a,z.1)::h) (zipCountLabels n as z.2)))≤F h
    rw [pathMean_join_exact]
    exact (sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left (ih as ((a,y)::h)) (Q.nonneg y))).trans
      (hStep h a)

#print axioms physical_ordered_pop_batch_pushes_micro_potential
#print axioms physical_fixed_count_terminal_potential
end
end JSP960.CriticalQuery.FixedSample

