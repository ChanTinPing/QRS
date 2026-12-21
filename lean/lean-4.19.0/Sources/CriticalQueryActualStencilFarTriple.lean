module

public import CriticalQueryActualStencilIsolatedTriple
public import CriticalQueryActualShortPieceBalls
@[expose] public section

/-! Physical past-row collision estimate. If two of the three marks
are farther apart than the kept-radius bound, no possible tree
normalization puts all three roles into one short piece. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A} {S : Finset (Fin A.known)} {m : ℕ}
local notation "Kept" => (Subtype (fun x : ↥(actualOrdinalHull A S) => x ∈ actualKeptOrdinalHull A hA S m))

theorem actual_piece_mark_far_different (x y : ↥S)
    (hFar : y.val.val∉ordinalClosedBall A (4*S.card*(m+1)) x.val.val) :
    actualPieceOfMark (hA:=hA) (m:=m) x≠actualPieceOfMark y := by
  intro hEq
  have h := actual_piece_pair_in_small_ball
    (actual_kept_hull_mark (hF:=hA) m x) (actual_kept_hull_mark (hF:=hA) m y) hEq
  rw [actual_kept_hull_mark_read,actual_kept_hull_mark_read] at h
  exact hFar h

theorem actual_piece_triple_at_least_two_pieces
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (d : V)
    (x y z : ↥S)
    (hxy : actualPieceOfMark (hA:=hA) (m:=m) x≠actualPieceOfMark y) :
    pathMean (independentPieceLaws (fun b : Kept=>actualGeometricPieceLaw G Wh d b))
      (fun w=>distinctTriplePayoff G (actualPieceMarkLabel w x) (actualPieceMarkLabel w y)
        (actualPieceMarkLabel w z))≤
      (4^(2*S.card*(m+1))/(Fintype.card V:ℝ))*((Wh.Δ:ℝ)*Wh.B) := by
  by_cases hxz : actualPieceOfMark (hA:=hA) (m:=m) x=actualPieceOfMark z
  · have hyz : actualPieceOfMark (hA:=hA) (m:=m) z≠actualPieceOfMark y := hxz ▸ hxy
    have H := actual_piece_triple_isolated_mean G Wh d z x y hyz hxy
    have he (w : (b : Kept)→Fin (actualPieceFiber b).card→V) :
        distinctTriplePayoff G (actualPieceMarkLabel w x) (actualPieceMarkLabel w y) (actualPieceMarkLabel w z)=
          distinctTriplePayoff G (actualPieceMarkLabel w z) (actualPieceMarkLabel w x) (actualPieceMarkLabel w y) :=
      (distinct_triple_payoff_rot G _ _ _).symm
    simpa only [←he] using H
  · have H := actual_piece_triple_isolated_mean G Wh d y z x hxy.symm (fun h=>hxz h.symm)
    have he (w : (b : Kept)→Fin (actualPieceFiber b).card→V) :
        distinctTriplePayoff G (actualPieceMarkLabel w x) (actualPieceMarkLabel w y) (actualPieceMarkLabel w z)=
          distinctTriplePayoff G (actualPieceMarkLabel w y) (actualPieceMarkLabel w z) (actualPieceMarkLabel w x) :=
      distinct_triple_payoff_rot G _ _ _
    simpa only [←he] using H

include hA in
theorem actual_frozen_triple_codegree_far_charge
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
    (x y z : ↥S) (hFar : y.val.val∉ordinalClosedBall A (4*S.card*(m+1)) x.val.val) :
    let Q := orderedFixedReferenceCounts G T W n h a
    let labels := fun w=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a w))
    pathMean Q (fun w=>distinctTriplePayoff G
      ((labels w).getD x.val.val d) ((labels w).getD y.val.val d) ((labels w).getD z.val.val d))≤
      (((2:ℝ)^m*4)^(2*S.card*(m+1)))*
        ((4^(2*S.card*(m+1))/(Fintype.card V:ℝ))*((Wh.Δ:ℝ)*Wh.B)) := by
  let f := fun (w : (b : Kept)→Fin (actualPieceFiber b).card→V)=>
    distinctTriplePayoff G (actualPieceMarkLabel w x) (actualPieceMarkLabel w y) (actualPieceMarkLabel w z)
  have h := actual_geometric_stencil_expectation G Wh T W d h n a hL hLen hAct
    hHalfRoot hHalfChild hNoEarlier hF hMix f (fun _=>distinct_triple_payoff_nonneg _ _ _ _)
  simp only [f,actual_piece_mark_read] at h
  exact h.trans (mul_le_mul_of_nonneg_left (actual_piece_triple_at_least_two_pieces G Wh d x y z
    (actual_piece_mark_far_different x y hFar)) (by positivity))

#print axioms actual_frozen_triple_codegree_far_charge
end
end JSP960.CriticalQuery.FixedSample
