module

public import CriticalQueryActualLateTally
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_literal_late_initial_invariant
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card) :
    literalLatePhysicalInvariant G Wh (initCanonical univ Wh.r hr) W d [] := by
  refine ⟨pair_replay_initial_full_host G W d Wh.r Wh.cap hr,?_,?_,?_⟩
  · rfl
  · simp [ordinalQueueSuffix,ordinalPopCount,ordinalFromCounts]
  · simp [physicalProcessedOrdinals,orderedFineCursor,orderedCanonicalHistory,
      initCanonical,initialState,chronologicalOrderedBirths]

theorem actual_literal_late_tally_exact_on_support
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (b : ℝ) (f : V→ℝ) (s : ℕ)
    (n j : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hi : literalLatePhysicalInvariant G Wh T W d h) (hK : h.length+n≤Wh.K)
    (hw : 0<(pathLaw (orderedLiftKernel G T W
      (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r))) h n).mass w) :
    let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
      cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
    let g := finitePotential G b f s
    haveI : DecidablePred (literalLateLiftGuard G Wh T W d) := Classical.decPred _
    literalLateTally f g (orderedFineCursor G T W (finalHistory n h w))-
      literalLateTally f g (orderedFineCursor G T W h)=
      score (orderedGuardedPhysicalScore G T W g L (literalLateLiftGuard G Wh T W d))
        (fun _=>true) n j h w+
      score (literalLateDeterministicError G T W b f s L) (fun _=>true) n j h w := by
  classical
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let K := orderedLiftKernel G T W L
  induction n generalizing h j with
  | zero => simp [finalHistory,score]
  | succ n ih =>
    have hLen : h.length<Wh.K := by omega
    change 0<(K h).mass w.1*(pathLaw K (w.1::h) n).mass w.2 at hw
    have hw1 := pos_of_mul_pos_left hw ((pathLaw K (w.1::h) n).nonneg _)
    have hw2 := pos_of_mul_pos_right hw ((K h).nonneg _)
    let M := orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h))
    change 0<(L (h.map Prod.fst)).mass w.1.1*(M w.1.1).mass w.1.2 at hw1
    have ha := pos_of_mul_pos_left hw1 ((M w.1.1).nonneg _)
    have hz := pos_of_mul_pos_right hw1 ((L (h.map Prod.fst)).nonneg _)
    have hi' := actual_literal_late_physical_invariant_step G Wh T W d p hp hp1 h w.1.1 w.1.2 hi hLen ha hz
    have hTail : (w.1::h).length+n≤Wh.K := by simp only [List.length_cons]; omega
    have ht := ih (j+1) (w.1::h) w.2 hi' hTail hw2
    have hs := actual_literal_late_tally_step G Wh T W d p hp hp1 b f s h w.1.1 w.1.2 hi hLen ha hz
    dsimp only at hs ht ⊢
    simp only [score,ite_true,finalHistory]
    linarith only [ht,hs]

#print axioms actual_literal_late_initial_invariant
#print axioms actual_literal_late_tally_exact_on_support
end
end JSP960.CriticalQuery.FixedSample
