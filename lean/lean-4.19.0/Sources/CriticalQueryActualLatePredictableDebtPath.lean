module

public import CriticalQueryActualLatePredictableDebt
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_late_pay_predictable_path
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (hW : Wh.cap≤W+2) (hC : 0<Wh.cap)
    (D t b e : ℝ) (hN : 1<(Fintype.card V:ℝ)) (hD : 0<D) (ht : 0≤t) (hb : 0≤b)
    (hp : 0<D/((Fintype.card V:ℝ)-1)) (hp1 : D/((Fintype.card V:ℝ)-1)<1)
    (f : V→ℝ) (s : ℕ)
    (hPot : ∀ y,|finitePotential G ((Wh.r:ℝ)/Fintype.card V) f s y|≤b)
    (hRem : ∀ y,|(hostStep G ((Wh.r:ℝ)/Fintype.card V))^[s] f y|≤e)
    (n j : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hi : literalLatePhysicalInvariant G Wh T W d h) (hK : h.length+n≤Wh.K)
    (hw : 0<(pathLaw (orderedLiftKernel G T W
      (cappedIntegerReference (D/((Fintype.card V:ℝ)-1)) hp hp1 Wh.cap (literalReferenceRemaining Wh.r))) h n).mass w) :
    let N : ℝ := Fintype.card V
    let p := D/(N-1)
    let p0 := (Wh.r:ℝ)/N
    let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
      cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
    let U := actualLateFixedPredictableError N D t Wh.r Wh.K Wh.cap Wh.B
    |score (literalLateDeterministicError G T W p0 f s L) (fun _=>true) n j h w|≤
      literalLateDebt G D p0 b U e (orderedFineCursor G T W (finalHistory n h w))-
       literalLateDebt G D p0 b U e (orderedFineCursor G T W h) := by
  let N : ℝ := Fintype.card V
  let p := D/(N-1)
  let p0 := (Wh.r:ℝ)/N
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let K := orderedLiftKernel G T W L
  induction n generalizing h j with
  | zero => simp [score,finalHistory]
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
    have hh := ih (j+1) (w.1::h) w.2 hi' hTail hw2
    have hs := actual_late_pay_predictable_increment G Wh T W d hW hC D t b e hN hD ht hb hp hp1
      f s hPot hRem h w.1.1 w.1.2 hi hLen ha hz
    dsimp only at hh hs ⊢
    simp only [score,ite_true,finalHistory]
    apply (abs_add_le _ _).trans
    exact (add_le_add hs hh).trans_eq (by ring)

theorem actual_late_signed_processed_potential_budget
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (hW : Wh.cap≤W+2) (hC : 0<Wh.cap)
    (D t b e : ℝ) (hN : 1<(Fintype.card V:ℝ)) (hD : 0<D) (ht : 0≤t) (hb : 0≤b)
    (hp : 0<D/((Fintype.card V:ℝ)-1)) (hp1 : D/((Fintype.card V:ℝ)-1)<1)
    (f : V→ℝ) (s : ℕ)
    (hPot : ∀ y,|finitePotential G ((Wh.r:ℝ)/Fintype.card V) f s y|≤b)
    (hRem : ∀ y,|(hostStep G ((Wh.r:ℝ)/Fintype.card V))^[s] f y|≤e)
    (n : ℕ) (w : Path (IntegerAction W×OrderedArrival W V) n) (hn : n≤Wh.K)
    (hw : 0<(pathLaw (orderedLiftKernel G (initCanonical univ Wh.r hr) W
      (cappedIntegerReference (D/((Fintype.card V:ℝ)-1)) hp hp1 Wh.cap (literalReferenceRemaining Wh.r))) [] n).mass w) :
    let N : ℝ := Fintype.card V
    let p := D/(N-1)
    let p0 := (Wh.r:ℝ)/N
    let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
      cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
    let T := initCanonical univ Wh.r hr
    let C := orderedFineCursor G T W (finalHistory n [] w)
    let U := actualLateFixedPredictableError N D t Wh.r Wh.K Wh.cap Wh.B
    let g := finitePotential G p0 f s
    haveI : DecidablePred (literalLateLiftGuard G Wh T W d) := Classical.decPred _
    |scoreSum f C.state.processed|≤
      |score (orderedGuardedPhysicalScore G T W g L (literalLateLiftGuard G Wh T W d))
        (fun _=>true) n 0 [] w|+b*((active C.state.queue).length:ℝ)+literalLateDebt G D p0 b U e C := by
  classical
  let T := initCanonical univ Wh.r hr
  let N : ℝ := Fintype.card V
  let p := D/(N-1)
  let p0 := (Wh.r:ℝ)/N
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let C := orderedFineCursor G T W (finalHistory n [] w)
  let U := actualLateFixedPredictableError N D t Wh.r Wh.K Wh.cap Wh.B
  let g := finitePotential G p0 f s
  have hK : ([] : List (IntegerAction W×OrderedArrival W V)).length+n≤Wh.K := by simpa using hn
  have hi := actual_literal_late_initial_invariant G Wh W d hr
  have hSolve := actual_literal_late_tally_exact_on_support G Wh T W d p hp hp1 p0 f s n 0 [] w hi hK hw
  have hPay := actual_late_pay_predictable_path G Wh T W d hW hC D t b e hN hD ht hb hp hp1 f s
    hPot hRem n 0 [] w hi hK hw
  have hInit : (orderedFineCursor G T W []).state=initialState (univ : Finset V) := rfl
  dsimp only at hSolve hPay ⊢
  rw [literalLateTally,literalLateTally,hInit] at hSolve
  have hz : literalLateDebt G D p0 b U e (orderedFineCursor G T W [])=0 := by
    simp only [literalLateDebt,hInit,initialState,card_empty,Nat.cast_zero,mul_zero,
      scoreSum,sum_empty,add_zero]
  change _≤literalLateDebt G D p0 b U e C-literalLateDebt G D p0 b U e (orderedFineCursor G T W []) at hPay
  rw [hz,sub_zero] at hPay
  have hB : |queueWeight g C.state|≤b*((active C.state.queue).length:ℝ) := by
    unfold queueWeight
    let al := active C.state.queue
    change |FIFO.weight g al|≤b*(al.length:ℝ)
    induction al with
    | nil => simp [FIFO.weight]
    | cons x xs ih =>
      simp only [FIFO.weight,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
      exact (abs_add_le _ _).trans ((add_le_add (hPot x) ih).trans_eq (by ring))
  have hInit0 : scoreSum f (initialState (univ : Finset V)).processed+
      queueWeight g (initialState (univ : Finset V))=0 := by
    simp [initialState,scoreSum,queueWeight,active,FIFO.weight]
  have hEqual : scoreSum f C.state.processed=
      score (orderedGuardedPhysicalScore G T W g L (literalLateLiftGuard G Wh T W d)) (fun _=>true) n 0 [] w+
      score (literalLateDeterministicError G T W p0 f s L) (fun _=>true) n 0 [] w-
        queueWeight g C.state := by
    change scoreSum f C.state.processed+queueWeight g C.state-
      (scoreSum f (initialState (univ : Finset V)).processed+queueWeight g (initialState (univ : Finset V)))=
      _ at hSolve
    linarith only [hSolve,hInit0]
  rw [hEqual]
  let A := score (orderedGuardedPhysicalScore G T W g L (literalLateLiftGuard G Wh T W d)) (fun _=>true) n 0 [] w
  let X := score (literalLateDeterministicError G T W p0 f s L) (fun _=>true) n 0 [] w
  let Q := queueWeight g C.state
  change |A+X-Q|≤|A|+b*((active C.state.queue).length:ℝ)+literalLateDebt G D p0 b U e C
  change |X|≤literalLateDebt G D p0 b U e C at hPay
  change |Q|≤b*((active C.state.queue).length:ℝ) at hB
  exact (abs_sub (A+X) Q).trans
    ((add_le_add ((abs_add_le A X).trans (add_le_add_right hPay _)) hB).trans_eq (by ring))

#print axioms actual_late_signed_processed_potential_budget
end
end JSP960.CriticalQuery.FixedSample
