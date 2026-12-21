module

public import CriticalQueryActualDistinctTriplePayoff
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A} {S : Finset (Fin A.known)} {m : ℕ}
local notation "Kept" => (Subtype (fun x : ↥(actualOrdinalHull A S) => x ∈ actualKeptOrdinalHull A hA S m))

omit [Fintype V] [DecidableEq V] in
def actualPieceOfMark (x : ↥S) : Kept :=
  actualPieceRoot (actual_kept_hull_mark (hF:=hA) m x)

omit [Fintype V] [DecidableEq V] in
def actualSlotOfMark (x : ↥S) : Fin (actualPieceFiber (actualPieceOfMark (hA:=hA) (m:=m) x)).card :=
  actualPieceSlot (actual_kept_hull_mark (hF:=hA) m x)

omit [Fintype V] [DecidableEq V] in
def actualPieceMarkLabel (w : (b : Kept)→Fin (actualPieceFiber b).card→V) (x : ↥S) : V :=
  w (actualPieceOfMark x) (actualSlotOfMark x)

omit [Fintype V] [DecidableEq V] in
theorem actual_piece_mark_read (labels : List V) (d : V) (x : ↥S) :
    actualPieceMarkLabel (hA:=hA) (m:=m)
      (fun b i=>labels.getD (actualKeptOrdinalRank (actualPieceNode b i)) d) x=
      labels.getD x.val.val d := by
  unfold actualPieceMarkLabel actualPieceOfMark actualSlotOfMark
  dsimp only
  rw [actual_piece_slot_read,actual_kept_hull_mark_read]

omit [Fintype V] [DecidableEq V] in
theorem actual_piece_mark_split_unchanged
    (b : Kept) (x : ↥S) (hx : actualPieceOfMark (hA:=hA) (m:=m) x≠b)
    (rest : (u : {u : Kept // u≠b})→Fin (actualPieceFiber u.val).card→V)
    (z : Fin (actualPieceFiber b).card→V) :
    actualPieceMarkLabel ((Equiv.piSplitAt b (fun j=>Fin (actualPieceFiber j).card→V)).symm (z,rest)) x=
      rest ⟨actualPieceOfMark x,hx⟩ (actualSlotOfMark x) := by
  simp [actualPieceMarkLabel,Equiv.piSplitAt,hx]

omit [Fintype V] [DecidableEq V] in
theorem actual_piece_mark_split_own
    (x : ↥S) (rest : (u : {u : Kept // u≠actualPieceOfMark x})→Fin (actualPieceFiber u.val).card→V)
    (z : Fin (actualPieceFiber (actualPieceOfMark x)).card→V) :
    actualPieceMarkLabel ((Equiv.piSplitAt (actualPieceOfMark x)
        (fun j=>Fin (actualPieceFiber j).card→V)).symm (z,rest)) x=
      z (actualSlotOfMark x) := by
  simp [actualPieceMarkLabel,Equiv.piSplitAt]

theorem actual_piece_triple_isolated_fiber
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (d : V)
    (x y z : ↥S)
    (hx : actualPieceOfMark (hA:=hA) (m:=m) x≠actualPieceOfMark z)
    (hy : actualPieceOfMark (hA:=hA) (m:=m) y≠actualPieceOfMark z)
    (rest : (u : {u : Kept // u≠actualPieceOfMark z})→Fin (actualPieceFiber u.val).card→V) :
    pathMean (actualGeometricPieceLaw G Wh d (actualPieceOfMark z))
      (fun v=>
        let w := (Equiv.piSplitAt (actualPieceOfMark z)
          (fun b=>Fin (actualPieceFiber b).card→V)).symm (v,rest)
        distinctTriplePayoff G (actualPieceMarkLabel w x) (actualPieceMarkLabel w y)
          (actualPieceMarkLabel w z)) ≤
        (4^(2*S.card*(m+1))/(Fintype.card V:ℝ))*((Wh.Δ:ℝ)*Wh.B) := by
  simp only [actual_piece_mark_split_unchanged _ x hx,actual_piece_mark_split_unchanged _ y hy,
    actual_piece_mark_split_own]
  let b := actualPieceOfMark (hA:=hA) (m:=m) z
  let j := actualSlotOfMark (hA:=hA) (m:=m) z
  let u := rest ⟨actualPieceOfMark (hA:=hA) (m:=m) x,hx⟩ (actualSlotOfMark x)
  let v := rest ⟨actualPieceOfMark (hA:=hA) (m:=m) y,hy⟩ (actualSlotOfMark y)
  change pathMean (actualGeometricPieceLaw G Wh d b)
    ((fun w=>distinctTriplePayoff G u v w)∘(fun w=>w j))≤_
  rw [←pathMean_mapLaw]
  exact distinct_triple_at_weakly_uniform_label G _ u v Wh.Δ Wh.B (4^(2*S.card*(m+1))/(Fintype.card V:ℝ))
    (by positivity) (by positivity) (by positivity)
    (fun w=>by change ((neighbors G w).card:ℝ)≤_; exact_mod_cast Wh.degrees w)
    Wh.codegrees (actual_piece_one_label_mass G Wh d b j)

theorem actual_piece_triple_isolated_mean
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (d : V)
    (x y z : ↥S)
    (hx : actualPieceOfMark (hA:=hA) (m:=m) x≠actualPieceOfMark z)
    (hy : actualPieceOfMark (hA:=hA) (m:=m) y≠actualPieceOfMark z) :
    pathMean (independentPieceLaws (fun b : Kept=>actualGeometricPieceLaw G Wh d b))
      (fun w=>distinctTriplePayoff G (actualPieceMarkLabel w x) (actualPieceMarkLabel w y)
        (actualPieceMarkLabel w z)) ≤
      (4^(2*S.card*(m+1))/(Fintype.card V:ℝ))*((Wh.Δ:ℝ)*Wh.B) :=
  split_piece_fiber_upper _ (actualPieceOfMark z) _ _
    (actual_piece_triple_isolated_fiber G Wh d x y z hx hy)

#print axioms actual_piece_triple_isolated_fiber
#print axioms actual_piece_triple_isolated_mean
end
end JSP960.CriticalQuery.FixedSample
