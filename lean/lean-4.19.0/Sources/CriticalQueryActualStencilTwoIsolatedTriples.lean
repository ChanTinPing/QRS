module

public import CriticalQueryActualStencilIsolatedTriple
public import CriticalQueryActualStencilTwoPieceIntegral
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A} {S : Finset (Fin A.known)} {m : ℕ}
local notation "Kept" => (Subtype (fun x : ↥(actualOrdinalHull A S) => x ∈ actualKeptOrdinalHull A hA S m))

theorem actual_piece_triple_product_two_isolates
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (d : V)
    (u v a x y b : ↥S)
    (hU : actualPieceOfMark (hA:=hA) (m:=m) u≠actualPieceOfMark a)
    (hV : actualPieceOfMark (hA:=hA) (m:=m) v≠actualPieceOfMark a)
    (hX : actualPieceOfMark (hA:=hA) (m:=m) x≠actualPieceOfMark a)
    (hY : actualPieceOfMark (hA:=hA) (m:=m) y≠actualPieceOfMark a)
    (hB : actualPieceOfMark (hA:=hA) (m:=m) b≠actualPieceOfMark a)
    (hXb : actualPieceOfMark (hA:=hA) (m:=m) x≠actualPieceOfMark b)
    (hYb : actualPieceOfMark (hA:=hA) (m:=m) y≠actualPieceOfMark b) :
    pathMean (independentPieceLaws (fun i : Kept=>actualGeometricPieceLaw G Wh d i))
      (fun w=>distinctTriplePayoff G (actualPieceMarkLabel w u) (actualPieceMarkLabel w v)
        (actualPieceMarkLabel w a)*distinctTriplePayoff G (actualPieceMarkLabel w x)
          (actualPieceMarkLabel w y) (actualPieceMarkLabel w b))≤
      ((4^(2*S.card*(m+1))/(Fintype.card V:ℝ))*((Wh.Δ:ℝ)*Wh.B))^2 := by
  let pa := actualPieceOfMark (hA:=hA) (m:=m) a
  let P := fun i : Kept=>actualGeometricPieceLaw G Wh d i
  let C : ℝ := (4^(2*S.card*(m+1))/(Fintype.card V:ℝ))*((Wh.Δ:ℝ)*Wh.B)
  let f := fun (w : (j : Kept)→Fin (actualPieceFiber j).card→V)=>
    distinctTriplePayoff G (actualPieceMarkLabel w u) (actualPieceMarkLabel w v) (actualPieceMarkLabel w a)
  let g := fun (w : (j : Kept)→Fin (actualPieceFiber j).card→V)=>
    distinctTriplePayoff G (actualPieceMarkLabel w x) (actualPieceMarkLabel w y) (actualPieceMarkLabel w b)
  let q (rest : (j : {j : Kept // j≠pa})→Fin (actualPieceFiber j.val).card→V) :=
    distinctTriplePayoff G
      (rest ⟨actualPieceOfMark x,hX⟩ (actualSlotOfMark x))
      (rest ⟨actualPieceOfMark y,hY⟩ (actualSlotOfMark y))
      (rest ⟨actualPieceOfMark b,hB⟩ (actualSlotOfMark b))
  have hq (r) : 0≤q r := distinct_triple_payoff_nonneg _ _ _ _
  have hg (r) (p) : g ((Equiv.piSplitAt pa (fun j=>Fin (actualPieceFiber j).card→V)).symm (p,r))=q r := by
    unfold g q
    rw [actual_piece_mark_split_unchanged pa x hX,actual_piece_mark_split_unchanged pa y hY,
      actual_piece_mark_split_unchanged pa b hB]
  change pathMean (independentPieceLaws P) (fun w=>f w*g w)≤C^2
  have H := independent_piece_exclusive_product_bound P pa f g q C hq hg
    (actual_piece_triple_isolated_fiber G Wh d u v a hU hV)
  have H' := actual_piece_triple_isolated_mean G Wh d x y b hXb hYb
  change pathMean (independentPieceLaws P) g≤C at H'
  exact H.trans ((mul_le_mul_of_nonneg_left H' (by dsimp only [C]; positivity)).trans_eq
    (by rw [pow_two]))

#print axioms actual_piece_triple_product_two_isolates
end
end JSP960.CriticalQuery.FixedSample
