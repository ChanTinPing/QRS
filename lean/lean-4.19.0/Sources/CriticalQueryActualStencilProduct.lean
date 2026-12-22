module

public import CriticalQueryActualShortComponents
public import CriticalQueryActualGeometricStencil
public import CriticalQueryActualReducedPieceDomination
@[expose] public section

/-! The marked finite-rank law of actual lifted FIFO labels is dominated
by an explicit constant times independently generated normalized
tree walks; the component partition is constructed from the trace. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A} {S : Finset (Fin A.known)} {m : ℕ}
local notation "Kept" => (Subtype (fun x : ↥(actualOrdinalHull A S) => x ∈ actualKeptOrdinalHull A hA S m))

def actualGeometricPieceLaw (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (d : V) (b : Kept) : FiniteLaw (Fin (actualPieceFiber b).card→V) :=
  letI : Nonempty V := ⟨d⟩
  shortPieceLaw d (uniformFinite V) (ordinaryNeighborLaw G Wh.nonemptyRow)
    (fun i=>(actualPieceSource b i).parentIndex)
    (reduced_piece_local_earlier (fun b' : Kept=>(actualPieceFiber b').card)
      (fun b' i=>actualKeptOrdinalRank (actualPieceNode b' i)) b
      (actual_piece_node_strict b) actualPieceSource)

omit [Fintype V] [DecidableEq V] in
theorem actual_piece_multipliers_le :
    (∏ b : Kept,∏ i,(actualPieceSource b i).multiplier)≤
      ((2:ℝ)^m*4)^(2*S.card*(m+1)) := by
  have hbase : 1≤(2:ℝ)^m*4 := by have h : 1≤(2:ℝ)^m:=one_le_pow₀ (by norm_num); linarith
  have hW (b : Kept) (i : Fin (actualPieceFiber b).card) :
      (actualPieceSource b i).multiplier≤(2:ℝ)^m*4 := by
    have h := (actual_piece_source_compatible b i).2
    cases hS : actualPieceSource b i with
    | root hR => simpa [ReducedStencilSource.multiplier] using (show (2:ℝ)≤2^m*4 by
        have hh : 1≤(2:ℝ)^m:=one_le_pow₀ (by norm_num); linarith)
    | short j ho hP => simpa [ReducedStencilSource.multiplier] using
        (show (2:ℝ)≤2^m*4 by have hh : 1≤(2:ℝ)^m:=one_le_pow₀ (by norm_num); linarith)
    | mixed l path ht =>
      rw [hS] at h
      change l=m at h
      simp [ReducedStencilSource.multiplier,h]
  let J := Sigma (fun b : Kept=>Fin (actualPieceFiber b).card)
  have hcard : Fintype.card J≤2*S.card*(m+1) :=
    (Fintype.card_le_of_injective (fun q : J=>actualPieceNode q.1 q.2) actual_piece_sigma_injective).trans
      (by simpa only [Fintype.card_coe] using (actual_kept_hull_card (hA:=hA) (S:=S) m))
  have hPi :
      (∏ q : J,(actualPieceSource q.1 q.2).multiplier)≤((2:ℝ)^m*4)^(Fintype.card J) :=
    (Finset.prod_le_prod₀ (s:=(univ : Finset J)) (fun q _=>reduced_source_multiplier_nonneg (actualPieceSource q.1 q.2))
      (fun q _=>hW q.1 q.2)).trans_eq (by rw [prod_const,card_univ])
  simp only [J,Fintype.prod_sigma] at hPi
  exact hPi.trans (pow_le_pow_right₀ hbase hcard)

theorem actual_geometric_stencil_piece_domination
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
    (val : (b : Kept)→Fin (actualPieceFiber b).card→V) :
    let Q := orderedFixedReferenceCounts G T W n h a
    let labels := fun z=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))
    (mapLaw Q (fun z b i=>(labels z).getD (actualKeptOrdinalRank (actualPieceNode b i)) d)).mass val≤
      ((2:ℝ)^m*4)^(2*S.card*(m+1))*
        (independentPieceLaws (actualGeometricPieceLaw G Wh d)).mass val := by
  have hDom := actual_reduced_piece_product_domination G Wh T W d h n a hL hLen hAct
    hHalfRoot hHalfChild A hF (fun b : Kept=>(actualPieceFiber b).card)
    (fun b i=>actualKeptOrdinalRank (actualPieceNode b i)) actualPieceSource actual_piece_node_strict
    (fun b i=>by
      have H := (actual_piece_source_compatible b i).2
      cases hS : actualPieceSource b i with
      | root hR => exact True.intro
      | short j ho hP => exact True.intro
      | mixed l path ht => rw [hS] at H; change l=m at H; exact H.symm ▸ hMix)
    (fun b c i j k hi hj=>actual_piece_sigma_injective
      (actual_certified_sources_disjoint _ _ k
        (((actual_piece_source_compatible b i).1 k).mp hi)
        (((actual_piece_source_compatible c j).1 k).mp hj)))
    (fun b i=>by rw [hNoEarlier]; exact Nat.zero_le _)
    (fun b i=>(actualPieceNode b i).val.val.isLt) val
  dsimp only at hDom ⊢
  exact hDom.trans (mul_le_mul_of_nonneg_right
    (actual_piece_multipliers_le (A:=A) (hA:=hA) (S:=S) (m:=m)) (FiniteLaw.nonneg _ _))

#print axioms actual_piece_multipliers_le
#print axioms actual_geometric_stencil_piece_domination
end
end JSP960.CriticalQuery.FixedSample
