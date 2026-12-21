module

public import CriticalQueryActualStencilIndependentIntegrals
public import CriticalQueryActualShortPieceMarginal
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A} {S : Finset (Fin A.known)} {m : ℕ}
local notation "Kept" => (Subtype (fun x : ↥(actualOrdinalHull A S) => x ∈ actualKeptOrdinalHull A hA S m))

def actualPieceSlot (x : Kept) : Fin (actualPieceFiber (actualPieceRoot x)).card :=
  (actualPieceOrder (actualPieceRoot x)).symm ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem actual_piece_slot_read (x : Kept) :
    actualPieceNode (actualPieceRoot x) (actualPieceSlot x)=x := by
  unfold actualPieceSlot actualPieceNode
  rw [OrderIso.apply_symm_apply]

theorem actual_piece_one_label_mass (G : SimpleGraph V) [DecidableRel G.Adj]
    (Wh : FixedRawHostWindow G) (d : V) (b : Kept) (i : Fin (actualPieceFiber b).card) (x : V) :
    (mapLaw (actualGeometricPieceLaw G Wh d b) (fun w=>w i)).mass x≤
      4^(2*S.card*(m+1))/(Fintype.card V:ℝ) := by
  have H := actual_short_piece_role_rare G Wh d (actualPieceFiber b).card
    (fun j=>(actualPieceSource b j).parentIndex)
    (reduced_piece_local_earlier _ _ b (actual_piece_node_strict b) actualPieceSource) i x
  change (mapLaw (actualGeometricPieceLaw G Wh d b) (fun w=>w i)).mass x≤_ at H
  exact H.trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    ((card_le_card (Finset.subset_univ _)).trans (by
      simpa only [card_univ,Fintype.card_coe] using
        (actual_kept_hull_card (A:=A) (hA:=hA) (S:=S) m)))) (by positivity))

theorem actual_geometric_stencil_expectation
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (n : ℕ) (a : Path (IntegerAction W) n)
    (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length+n≤Wh.K)
    (hAct : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ x,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G x).card)
    (hNoEarlier : (chronologicalOrderedBirths h).length=0)
    (hF : A=ordinalFromCounts (finalHistory n (h.map Prod.fst) a))
    (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1)
    (f : ((b : Kept)→Fin (actualPieceFiber b).card→V)→ℝ) (hf : ∀ z,0≤f z) :
    let Q := orderedFixedReferenceCounts G T W n h a
    let labels := fun z=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))
    pathMean Q (fun z=>f (fun b i=>(labels z).getD (actualKeptOrdinalRank (actualPieceNode b i)) d))≤
      ((2:ℝ)^m*4)^(2*S.card*(m+1))*pathMean (independentPieceLaws (actualGeometricPieceLaw G Wh d)) f := by
  let Q := orderedFixedReferenceCounts G T W n h a
  let labels := fun z=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))
  let v := fun z (b : Kept) i=>(labels z).getD (actualKeptOrdinalRank (actualPieceNode b i)) d
  let Q' := mapLaw Q v
  let R := independentPieceLaws (fun b : Kept=>actualGeometricPieceLaw G Wh d b)
  let C := ((2:ℝ)^m*4)^(2*S.card*(m+1))
  change pathMean Q (f∘v)≤C*pathMean R f
  rw [←pathMean_mapLaw]
  change pathMean Q' f≤C*pathMean R f
  unfold pathMean
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  have H := actual_geometric_stencil_piece_domination G Wh T W d h n a hL hLen hAct
    hHalfRoot hHalfChild hNoEarlier hF hMix u
  change Q'.mass u≤C*R.mass u at H
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right H (hf u)

include hA in
theorem actual_stencil_lifted_score_one_mark
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (n : ℕ) (a : Path (IntegerAction W) n)
    (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length+n≤Wh.K)
    (hAct : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ x,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G x).card)
    (hNoEarlier : (chronologicalOrderedBirths h).length=0)
    (hF : A=ordinalFromCounts (finalHistory n (h.map Prod.fst) a))
    (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1)
    (k : ↥S) (f : V→ℝ) (hf : ∀ z,0≤f z) :
    let Q := orderedFixedReferenceCounts G T W n h a
    let labels := fun z=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))
    pathMean Q (fun z=>f ((labels z).getD k.val.val d))≤
      ((((2:ℝ)^m*4)^(2*S.card*(m+1)))*4^(2*S.card*(m+1))/(Fintype.card V:ℝ))*(∑ x,f x) := by
  let b := actualPieceRoot (actual_kept_hull_mark (hF:=hA) m k)
  let j := actualPieceSlot (actual_kept_hull_mark (hF:=hA) m k)
  let H := fun (w : (b' : Kept)→Fin (actualPieceFiber b').card→V)=>f (w b j)
  have HH := actual_geometric_stencil_expectation G Wh T W d h n a hL hLen hAct
    hHalfRoot hHalfChild hNoEarlier hF hMix H (fun w=>hf (w b j))
  dsimp only at HH
  have hin : actualPieceNode b j=actual_kept_hull_mark (hF:=hA) m k := actual_piece_slot_read _
  simp only [H,hin,actual_kept_hull_mark_read] at HH
  rw [independent_pieces_one_coordinate_mean (fun b' : Kept=>actualGeometricPieceLaw G Wh d b') b (fun x=>f (x j))] at HH
  have hV := actual_piece_one_label_mass G Wh d b j
  have hS : pathMean (actualGeometricPieceLaw G Wh d b) (fun x=>f (x j))≤
      (4^(2*S.card*(m+1))/(Fintype.card V:ℝ))*(∑ x,f x) := by
    change pathMean (actualGeometricPieceLaw G Wh d b) (f∘(fun x=>x j))≤_
    rw [←pathMean_mapLaw]
    unfold pathMean
    rw [mul_sum]
    exact sum_le_sum (fun x _=>mul_le_mul_of_nonneg_right (hV x) (hf x))
  dsimp only
  exact HH.trans ((mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by ring))

#print axioms actual_geometric_stencil_expectation
#print axioms actual_stencil_lifted_score_one_mark
end
end JSP960.CriticalQuery.FixedSample
