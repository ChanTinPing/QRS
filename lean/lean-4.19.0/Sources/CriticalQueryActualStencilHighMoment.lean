module

public import CriticalQueryActualStencilTripleSets
@[expose] public section

/-! Pointwise expected double-triple moment for each actual ordinal
geometry. Low/middle/high groups pay respectively zero/one/two
factors of the host neighbor-density Δ/N. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A} {S : Finset (Fin A.known)} {m : ℕ}
local notation "Kept" => (Subtype (fun x : ↥(actualOrdinalHull A S) => x ∈ actualKeptOrdinalHull A hA S m))

def actualIsolatedTripleRate (WhΔ WhB : ℕ) (J : ℕ) : ℝ :=
  (4^J/(Fintype.card V:ℝ))*((WhΔ:ℝ)*WhB)

theorem piece_triple_set_payoff_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (Wh : FixedRawHostWindow G) (X : Finset ↥S) (hX : X.card=3) (lab : ↥S→V) :
    0≤tripleSetPayoff G lab X ∧ tripleSetPayoff G lab X≤Wh.B := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<X.card)
  obtain ⟨x,_,y,_,_,_,_,he⟩ := three_set_has_pair_remainder X hX a ha
  rw [he,triple_set_payoff_in_order]
  exact ⟨distinct_triple_payoff_nonneg _ _ _ _,distinct_triple_payoff_le _ _ _ _
    Wh.B (by positivity) Wh.codegrees⟩

theorem actual_piece_triple_set_isolate_in_union
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (d : V)
    (X U : Finset ↥S) (hX : X.card=3) (hSub : X⊆U) (a : ↥S) (ha : a∈X)
    (hIso : a∉repeatedRole U (actualPieceOfMark (hA:=hA) (m:=m))) :
    pathMean (independentPieceLaws (fun i : Kept=>actualGeometricPieceLaw G Wh d i))
      (fun w=>tripleSetPayoff G (actualPieceMarkLabel w) X)≤
      actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (2*S.card*(m+1)) := by
  obtain ⟨x,hx,y,hy,hNX,hNY,_,he⟩:=three_set_has_pair_remainder X hX a ha
  have H := actual_piece_triple_isolated_mean G Wh d x y a
    (isolated_role_has_other_color _ U a x (hSub ha) (hSub hx) hNX.symm hIso)
    (isolated_role_has_other_color _ U a y (hSub ha) (hSub hy) hNY.symm hIso)
  simpa only [he,triple_set_payoff_in_order,actualIsolatedTripleRate] using H

theorem actual_piece_triple_sets_exclusive_first
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (d : V)
    (X Y : Finset ↥S) (hX : X.card=3) (hY : Y.card=3)
    (a b : ↥S) (ha : a∈X\Y) (hb : b∈Y)
    (hIsoA : a∉repeatedRole (X∪Y) (actualPieceOfMark (hA:=hA) (m:=m)))
    (hIsoB : b∉repeatedRole (X∪Y) (actualPieceOfMark (hA:=hA) (m:=m))) :
    pathMean (independentPieceLaws (fun i : Kept=>actualGeometricPieceLaw G Wh d i))
      (fun w=>tripleSetPayoff G (actualPieceMarkLabel w) X*
        tripleSetPayoff G (actualPieceMarkLabel w) Y)≤
      (actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (2*S.card*(m+1)))^2 := by
  have hA' := (mem_sdiff.mp ha).1
  have hAy := (mem_sdiff.mp ha).2
  obtain ⟨u,hu,v,hv,hUna,hVna,_,heX⟩:=three_set_has_pair_remainder X hX a hA'
  obtain ⟨x,hx,y,hy,hXnb,hYnb,_,heY⟩:=three_set_has_pair_remainder Y hY b hb
  let col : ↥S→Kept := actualPieceOfMark (hA:=hA) (m:=m)
  have hCoverA (j : ↥S) (hj : j∈X∪Y) (hne : j≠a) : col j≠col a :=
    isolated_role_has_other_color col (X∪Y) a j (mem_union_left _ hA') hj hne.symm hIsoA
  have hCoverB (j : ↥S) (hj : j∈X∪Y) (hne : j≠b) : col j≠col b :=
    isolated_role_has_other_color col (X∪Y) b j (mem_union_right _ hb) hj hne.symm hIsoB
  have hNeed (j : ↥S) (hj : j∈Y) : j≠a := fun h=>hAy (h ▸ hj)
  have H := actual_piece_triple_product_two_isolates G Wh d u v a x y b
    (hCoverA u (mem_union_left _ hu) hUna) (hCoverA v (mem_union_left _ hv) hVna)
    (hCoverA x (mem_union_right _ hx) (hNeed x hx)) (hCoverA y (mem_union_right _ hy) (hNeed y hy))
    (hCoverA b (mem_union_right _ hb) (hNeed b hb))
    (hCoverB x (mem_union_right _ hx) hXnb) (hCoverB y (mem_union_right _ hy) hYnb)
  simpa only [heX,heY,triple_set_payoff_in_order,actualIsolatedTripleRate] using H

theorem actual_piece_triple_sets_high_moment
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (d : V)
    (X Y : Finset ↥S) (hX : X.card=3) (hY : Y.card=3) (hI : (X∩Y).Nonempty)
    (hC : 4≤((X∪Y).image (actualPieceOfMark (hA:=hA) (m:=m))).card) :
    pathMean (independentPieceLaws (fun i : Kept=>actualGeometricPieceLaw G Wh d i))
      (fun w=>tripleSetPayoff G (actualPieceMarkLabel w) X*
        tripleSetPayoff G (actualPieceMarkLabel w) Y)≤
      (actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (2*S.card*(m+1)))^2 := by
  obtain ⟨a,b,hA',hB',hCase⟩ := two_triple_high_piece_isolated X Y
    (actualPieceOfMark (hA:=hA) (m:=m)) hX hY hI hC
  rcases hCase with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact actual_piece_triple_sets_exclusive_first G Wh d X Y hX hY a b ha hb hA' hB'
  · rw [union_comm X Y] at hA' hB'
    have H := actual_piece_triple_sets_exclusive_first G Wh d Y X hY hX a b ha hb hA' hB'
    exact (show (fun w : (i : Kept)→Fin (actualPieceFiber i).card→V=>
      tripleSetPayoff G (actualPieceMarkLabel w) Y*tripleSetPayoff G (actualPieceMarkLabel w) X)=_ from
      funext (fun _=>mul_comm _ _)) ▸ H

#print axioms actual_piece_triple_sets_high_moment
end
end JSP960.CriticalQuery.FixedSample
