module

public import CriticalQuerySupercriticalOneRoundTFProjection
public import CriticalQuerySupercriticalOneRoundMeans
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section

def nativeOneRoundVertexMean (k d : ℕ) (q : ℝ) : ℝ :=
  (k:ℝ)*nativeBinomialTail (k-1) d q

def nativeOneRoundEdgeMean (k d : ℕ) (q : ℝ) : ℝ :=
  (k.choose 2:ℝ)*q*(nativeBinomialTail (k-2) (d-1) q)^2

set_option maxHeartbeats 5900000 in
theorem native_tf_one_round_bad_budget (k d m L : ℕ) (q A B : ℝ)
    (hq : 0<q) (h1 : q<1) (hh : q≤1/2) (hA : 0<A) (hB : 0<B)
    (hM : nativeOneRoundVertexMean k d q+A≤m)
    (hL : (L:ℝ)+B≤nativeOneRoundEdgeMean k d q) :
    let f := nativePositionInducedReport k (nativeOneRoundCanvasSelect k d)
    let bad := fun y : Finset (Fin k)×Finset (Fin k×Fin k)=>m<y.1.card∨(nativeCanvasPositivePairs k y.2).card<L
    eventProb (mapLaw (nativeERResidualOrdinalLaw k q hq h1) f) bad≤
      ((k.choose 2:ℝ)*q*(1-q)*(4/A^2+((1+2*(d-1):ℕ):ℝ)^2/B^2))/
        Real.exp (-2*((k:ℝ)*q)^3) := by
  dsimp only
  let f := nativePositionInducedReport k (nativeOneRoundCanvasSelect k d)
  let bad := fun y : Finset (Fin k)×Finset (Fin k×Fin k)=>m<y.1.card∨(nativeCanvasPositivePairs k y.2).card<L
  let S := nativeFullPairRoster (Fin k)
  let P := bitField (E:=↥S) q hq.le h1.le
  let K (w : ↥S→Bool) := (nativeDegreeFilterVertices (nativeDegreeFilterSampleEdges S w) d).card
  let E (w : ↥S→Bool) := (nativeDegreeFilterEdges (nativeDegreeFilterSampleEdges S w) d).card
  have hK : pathMean P (fun w=>(K w:ℝ))=nativeOneRoundVertexMean k d q := by
    have h := (native_full_one_round_reference_means (V:=Fin k) d q hq.le h1.le).1
    simpa only [Fintype.card_fin] using! h
  have hE : pathMean P (fun w=>(E w:ℝ))=nativeOneRoundEdgeMean k d q := by
    have h := (native_full_one_round_reference_means (V:=Fin k) d q hq.le h1.le).2
    simpa only [Fintype.card_fin] using! h
  have hV := native_degree_filter_one_round_variance S (fun e he=>(mem_powersetCard.mp he).2) d q hq.le h1.le
  have hV₁ := (native_finite_event_chebyshev P (fun w=>(K w:ℝ)) (fun w=>m<K w) A hA (by
    intro w hw
    rw [hK]
    have hm : (m:ℝ)≤K w := by exact_mod_cast hw.le
    exact (show A≤(K w:ℝ)-nativeOneRoundVertexMean k d q by linarith only [hM,hm]).trans
      (le_abs_self _))).trans (div_le_div_of_nonneg_right hV.1 (sq_nonneg A))
  have hV₂ := (native_finite_event_chebyshev P (fun w=>(E w:ℝ)) (fun w=>E w<L) B hB (by
    intro w hw
    rw [hE,abs_sub_comm]
    have hL' : (E w:ℝ)≤L := by exact_mod_cast hw.le
    exact (show B≤nativeOneRoundEdgeMean k d q-(E w:ℝ) by linarith only [hL,hL']).trans
      (le_abs_self _))).trans (div_le_div_of_nonneg_right hV.2 (sq_nonneg B))
  have hRaw := (native_eventProb_or_le P (fun w=>m<K w) (fun w=>E w<L)).trans (add_le_add hV₁ hV₂)
  have hS : S.card=k.choose 2 := by unfold S nativeFullPairRoster; rw [card_powersetCard,card_univ,Fintype.card_fin]
  rw [hS] at hRaw
  have hRaw' : eventProb P (fun w=>m<K w∨E w<L)≤
      (k.choose 2:ℝ)*q*(1-q)*(4/A^2+((1+2*(d-1):ℕ):ℝ)^2/B^2) := by
    refine hRaw.trans_eq ?_
    ring
  have hRest := eventProb_bit_restrict S q hq.le h1.le (fun w=>m<K w∨E w<L)
  have hBadRaw : (fun w : Finset (Fin k)→Bool=>bad (f (nativeRawERPairs k w)))=
      (fun w=>m<K (fun e=>w e.val)∨E (fun e=>w e.val)<L) := by
    funext w
    unfold bad f
    rw [native_one_round_canvas_edge_chart,native_raw_er_sample_edges_chart]
    change _ = (m<(nativeDegreeFilterVertices (nativeDegreeFilterSampleEdges S (fun e=>w e.val)) d).card∨_)
    change (m<(nativeOneRoundCanvasSelect k d (nativeRawERPairs k w)).card∨_)=_
    unfold nativeOneRoundCanvasSelect
    rw [native_raw_er_sample_edges_chart]
    rfl
  refine (native_tf_projected_event_le_raw k q hq h1 hh _ f bad).trans ?_
  rw [hBadRaw,hRest]
  exact div_le_div_of_nonneg_right hRaw' (Real.exp_nonneg _)

#print axioms native_tf_one_round_bad_budget
end
end JSP960.CriticalQuery.FixedSample

