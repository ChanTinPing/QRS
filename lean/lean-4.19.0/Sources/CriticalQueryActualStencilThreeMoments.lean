module

public import CriticalQueryActualStencilHighMoment
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A} {S : Finset (Fin A.known)} {m : ℕ}
local notation "Kept" => (Subtype (fun x : ↥(actualOrdinalHull A S) => x ∈ actualKeptOrdinalHull A hA S m))

theorem actual_piece_triple_sets_middle_moment
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (d : V)
    (X Y : Finset ↥S) (hX : X.card=3) (hY : Y.card=3) (hI : (X∩Y).Nonempty)
    (hC : 3≤((X∪Y).image (actualPieceOfMark (hA:=hA) (m:=m))).card) :
    pathMean (independentPieceLaws (fun i : Kept=>actualGeometricPieceLaw G Wh d i))
      (fun w=>tripleSetPayoff G (actualPieceMarkLabel w) X*
        tripleSetPayoff G (actualPieceMarkLabel w) Y)≤
      (Wh.B:ℝ)*actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (2*S.card*(m+1)) := by
  let R := independentPieceLaws (fun i : Kept=>actualGeometricPieceLaw G Wh d i)
  let f := fun (w : (i : Kept)→Fin (actualPieceFiber i).card→V)=>tripleSetPayoff G (actualPieceMarkLabel w) X
  let g := fun (w : (i : Kept)→Fin (actualPieceFiber i).card→V)=>tripleSetPayoff G (actualPieceMarkLabel w) Y
  have hu := card_union_add_card_inter X Y
  have hi := card_pos.mpr hI
  obtain ⟨a,ha,hIso⟩:=at_least_one_isolated_role (X∪Y)
    (actualPieceOfMark (hA:=hA) (m:=m)) (by omega) hC
  have hNon : ∀ w,0≤f w ∧ 0≤g w := fun w=>
    ⟨(piece_triple_set_payoff_le G Wh X hX _).1,(piece_triple_set_payoff_le G Wh Y hY _).1⟩
  change pathMean R (fun w=>f w*g w)≤_
  rcases mem_union.mp ha with ha|ha
  · have H := actual_piece_triple_set_isolate_in_union G Wh d X (X∪Y) hX subset_union_left a ha hIso
    change pathMean R f≤_ at H
    have hM : pathMean R (fun w=>f w*g w)≤(Wh.B:ℝ)*pathMean R f := by
      unfold pathMean
      rw [mul_sum]
      apply sum_le_sum
      intro w _
      have hG : g w≤Wh.B := (piece_triple_set_payoff_le G Wh Y hY _).2
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (hNon w).1) (R.nonneg w)).trans_eq
        (by ring)
    exact hM.trans (mul_le_mul_of_nonneg_left H (by positivity))
  · have H := actual_piece_triple_set_isolate_in_union G Wh d Y (X∪Y) hY subset_union_right a ha hIso
    change pathMean R g≤_ at H
    have hM : pathMean R (fun w=>f w*g w)≤(Wh.B:ℝ)*pathMean R g := by
      unfold pathMean
      rw [mul_sum]
      apply sum_le_sum
      intro w _
      have hF : f w≤Wh.B := (piece_triple_set_payoff_le G Wh X hX _).2
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF (hNon w).2) (R.nonneg w)).trans_eq
        (by ring)
    exact hM.trans (mul_le_mul_of_nonneg_left H (by positivity))

theorem actual_piece_triple_sets_low_moment
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (d : V)
    (X Y : Finset ↥S) (hX : X.card=3) (hY : Y.card=3) :
    pathMean (independentPieceLaws (fun i : Kept=>actualGeometricPieceLaw G Wh d i))
      (fun w=>tripleSetPayoff G (actualPieceMarkLabel w) X*
        tripleSetPayoff G (actualPieceMarkLabel w) Y)≤ (Wh.B:ℝ)^2 := by
  let R := independentPieceLaws (fun i : Kept=>actualGeometricPieceLaw G Wh d i)
  let f := fun (w : (i : Kept)→Fin (actualPieceFiber i).card→V)=>tripleSetPayoff G (actualPieceMarkLabel w) X
  let g := fun (w : (i : Kept)→Fin (actualPieceFiber i).card→V)=>tripleSetPayoff G (actualPieceMarkLabel w) Y
  change (∑ w,R.mass w*(f w*g w))≤_
  calc
    _ ≤ ∑ w,R.mass w*(Wh.B:ℝ)^2 := by
      apply sum_le_sum
      intro w _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (piece_triple_set_payoff_le G Wh X hX _).2
        (piece_triple_set_payoff_le G Wh Y hY _).2 (piece_triple_set_payoff_le G Wh Y hY _).1
        (by positivity)) (R.nonneg w)
    _ = _ := by rw [←sum_mul,R.total,one_mul]

include hA in
theorem actual_frozen_triple_square_term_by_its_pieces
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (n : ℕ) (a : Path (IntegerAction W) n)
    (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length+n≤Wh.K)

    (hAct : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (hNoEarlier : (chronologicalOrderedBirths h).length=0)
    (hF : A=ordinalFromCounts (finalHistory n (h.map Prod.fst) a))
    (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1)
    (X Y : Finset ↥S) (hX : X.card=3) (hY : Y.card=3) (hI : (X∩Y).Nonempty) :
    let Q := orderedFixedReferenceCounts G T W n h a
    let label := fun w (x : ↥S)=> (chronologicalOrderedBirths
      (finalHistory n h (zipCountLabels n a w))).getD x.val.val d
    let k := ((X∪Y).image (actualPieceOfMark (hA:=hA) (m:=m))).card
    let E := actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (2*S.card*(m+1))
    pathMean Q (fun w=>tripleSetPayoff G (label w) X*tripleSetPayoff G (label w) Y)≤
      ((2:ℝ)^m*4)^(2*S.card*(m+1))*(if 4≤k then E^2 else if 3≤k then (Wh.B:ℝ)*E else (Wh.B:ℝ)^2) := by
  let f := fun (w : (i : Kept)→Fin (actualPieceFiber i).card→V)=>
    tripleSetPayoff G (actualPieceMarkLabel w) X*tripleSetPayoff G (actualPieceMarkLabel w) Y
  have H := actual_geometric_stencil_expectation G Wh T W d h n a hL hLen hAct
    hHalfRoot hHalfChild hNoEarlier hF hMix f
    (fun w=>mul_nonneg (piece_triple_set_payoff_le G Wh X hX _).1 (piece_triple_set_payoff_le G Wh Y hY _).1)
  have hRead (w : Path (OrderedArrival W V) n) :
      (fun x : ↥S=>actualPieceMarkLabel (hA:=hA) (m:=m) (fun b i=>
        (chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a w))).getD
          (actualKeptOrdinalRank (actualPieceNode b i)) d) x)=
        (fun x : ↥S=>(chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a w))).getD
          x.val.val d) := funext (actual_piece_mark_read (hA:=hA) (m:=m) _ d)
  dsimp only [f] at H
  simp_rw [hRead] at H
  dsimp only
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hi : 4≤((X∪Y).image (actualPieceOfMark (hA:=hA) (m:=m))).card
  · rw [ite_eq_left hi]
    exact actual_piece_triple_sets_high_moment G Wh d X Y hX hY hI hi
  · rw [ite_eq_right hi]
    by_cases hmid : 3≤((X∪Y).image (actualPieceOfMark (hA:=hA) (m:=m))).card
    · rw [ite_eq_left hmid]
      exact actual_piece_triple_sets_middle_moment G Wh d X Y hX hY hI hmid
    · rw [ite_eq_right hmid]
      exact actual_piece_triple_sets_low_moment G Wh d X Y hX hY

#print axioms actual_frozen_triple_square_term_by_its_pieces
end
end JSP960.CriticalQuery.FixedSample
