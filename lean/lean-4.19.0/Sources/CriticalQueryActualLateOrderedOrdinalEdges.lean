module

public import CriticalQueryActualLateOrderedOrdinalRowEdges
public import CriticalQueryActualLateExactPrefixTF
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def ordinalObservedEdges (W r : ℕ) :
    (n : ℕ)→List (IntegerAction W)→CriticalExactPrefixTape W n r→Finset (ℕ×ℕ)
  | 0,_,_=>∅
  | n+1,h,a=>ordinalObservedRow h a.1.1 a.2.1∪ordinalObservedEdges W r n (a.1.1::h) (a.1.2,a.2.2)

omit [Fintype V] [DecidableEq V] in
theorem ordered_history_birth_append {W : ℕ} (n : ℕ)
    (h : List (IntegerAction W×OrderedArrival W V))
    (w : Path (IntegerAction W×OrderedArrival W V) n) :
    ∃ B, chronologicalOrderedBirths (finalHistory n h w)=chronologicalOrderedBirths h++B := by
  induction n generalizing h with
  | zero => exact ⟨[],by rw [List.append_nil]; rfl⟩
  | succ n ih =>
    obtain ⟨B,hB⟩:=ih (w.1::h) w.2
    exact ⟨orderedArrivalBirthList w.1.2++B,by simpa only [finalHistory,chronologicalOrderedBirths,List.append_assoc] using hB⟩

omit [Fintype V] in
theorem exact_tape_vertices_edges_cons_option (a : Option (ExactBirthEvent V)) (t : List (ExactBirthEvent V)) :
    exactTapeEdges (a.toList++t)=(match a with | none=>∅ | some z=>z.edges)∪exactTapeEdges t := by
  cases a <;> simp [exactTapeEdges]

theorem true_ordinal_row_pairs_bounded (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W r : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hI : trueOrderedOrdinalInvariant G T W r d h)
    {a : IntegerAction W} {z : OrderedArrival W V} {E : LiveState V}
    (hs : LiteralLatePhysicalStep G W (orderedFineCursor G T W h).state a z E) :
    ∀ e∈ordinalObservedRow (h.map Prod.fst) a (actualLateMaskMarkSet G W r 0 0 d h a z),
      e.1<(chronologicalOrderedBirths ((a,z)::h)).length ∧
      e.2<(chronologicalOrderedBirths ((a,z)::h)).length := by
  cases hs with
  | restart x hc hx => simp [ordinalObservedRow]
  | pop x xs m w hc hd =>
    let A := ordinalFromCounts (h.map Prod.fst)
    let p := ordinalPopCount (h.map Prod.fst)
    let L := chronologicalOrderedBirths h
    let B := drawnOrderList m.val w
    let M := actualLateMaskMarkSet G W r 0 0 d h (some m) (orderedChildPayload m w)
    let E := (range m.val).image (fun i=>(A.known+i,p))∪M.image (fun e=>(A.known+e.1.val,e.2.val))
    have hSize : A.known=L.length := hI.1.aligned.1
    have hLen : B.length=m.val := (ordered_draw_admissible_geometry _ _ _ hd).2.1
    have hQueue : p≤A.known := hI.2.2.1.1
    have hp : p<A.known := by
      have hS : A.queue=List.range' p (A.known-p):=hI.2.2.1.2
      by_contra hh
      have h0 : A.known-p=0:=by omega
      have h0' : A.queue=[] := by rw [hS,h0]; rfl
      have hAl := hI.1.aligned.2
      change A.queue.map (fun i=>L.getD i d)=active (orderedFineCursor G T W h).state.queue at hAl
      rw [h0',List.map_nil] at hAl
      simp [active,hc] at hAl
    have hBound (e : ℕ×ℕ) (he : e∈E) : e.1<A.known+m.val ∧ e.2<A.known+m.val := by
      rcases mem_union.mp he with he|he
      · obtain ⟨i,hi,rfl⟩:=mem_image.mp he
        have hi' := mem_range.mp hi
        exact ⟨by dsimp; omega,by dsimp; omega⟩
      · obtain ⟨i,hi,rfl⟩:=mem_image.mp he
        have he := (actual_literal_row_marker_iff G W r 0 0 d h m w i).mp hi
        have hh := literal_surplus_mask_positional r 0 0 (h.map Prod.fst) m i he.1
        have hl : i.1.val<m.val := hh.1
        have hr : i.2.val<A.known := hh.2.2.1
        exact ⟨by dsimp; omega,by dsimp; omega⟩
    intro e he
    change e∈symmetrizeOrderedPairs E at he
    change e.1<(L++B).length ∧ e.2<(L++B).length
    rw [List.length_append,←hSize,hLen]
    rcases mem_union.mp he with he|he
    · exact hBound e he
    · obtain ⟨f,hf,rfl⟩:=mem_image.mp he
      exact And.symm (hBound f hf)

theorem chronological_marked_readout_succ {C X A : Type*}
    [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (marks : List (C×X)→C→X→Finset A) (n : ℕ) (h : List (C×X)) (a : C×X) (w : Path (C×X) n) :
    chronologicalMarkedReadout marks (n+1) h (a,w)=
      let z := chronologicalMarkedReadout marks n (a::h) w
      ((a.1,z.1),(marks h a.1 a.2,z.2)) := rfl

set_option maxHeartbeats 1250000 in
theorem true_critical_visible_edges_decode
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W r n : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hI : trueOrderedOrdinalInvariant G T W r d h) (hEarly : h.length+n≤r)
    (hCap : ∀ x,(hostHits G x (orderedFineCursor G T W h).state.unseen).card≤W+2)
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hw : 0<(pathLaw (orderedTrueKernel G T W) h n).mass w) :
    let L := chronologicalOrderedBirths (finalHistory n h w)
    let g := actualLateMaskMarkSet G W r 0 0 d
    (ordinalObservedEdges W r n (h.map Prod.fst) (chronologicalMarkedReadout g n h w)).image
      (Prod.map (fun i=>L.getD i d) (fun i=>L.getD i d))=
      exactTapeEdges (orderedExactRecording G W n (orderedFineCursor G T W h) w) := by
  classical
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩:=w
    let K := orderedTrueKernel G T W
    change 0<(K h).mass a*(pathLaw K (a::h) n).mass w at hw
    have h1 := pos_of_mul_pos_left hw ((pathLaw K (a::h) n).nonneg _)
    have h2 := pos_of_mul_pos_right hw ((K h).nonneg _)
    obtain ⟨hS,hIN⟩:=true_ordered_ordinal_step G T W r d h hI (by omega) hCap a h1
    have hU := ordered_advance_unseen_subset G (orderedFineCursor G T W h) W a.2
    have hCN (x : V) : (hostHits G x (orderedFineCursor G T W (a::h)).state.unseen).card≤W+2 :=
      (card_le_card (filter_subset_filter _ hU)).trans (hCap _)
    have hL : (a::h).length+n≤r := by simp only [List.length_cons]; omega
    have hPrev := true_exact_ordinal_row_edges G T W r d h hI hS
    have hBound := true_ordinal_row_pairs_bounded G T W r d h hI hS
    let L := chronologicalOrderedBirths (a::h)
    let L' := chronologicalOrderedBirths (finalHistory n (a::h) w)
    let g := actualLateMaskMarkSet G W r 0 0 d
    let B := ordinalObservedRow (h.map Prod.fst) a.1 (g h a.1 a.2)
    have hF : B.image (Prod.map (fun i=>L'.getD i d) (fun i=>L'.getD i d))=
        B.image (Prod.map (fun i=>L.getD i d) (fun i=>L.getD i d)) := by
      obtain ⟨Z,hZ⟩:=ordered_history_birth_append n (a::h) w
      change L'=L++Z at hZ
      apply image_congr
      intro e he
      have hb : e.1<L.length ∧ e.2<L.length := hBound _ he
      rw [hZ]
      exact Prod.ext (ordinal_preappend_getD L Z d e.1 hb.1) (ordinal_preappend_getD L Z d e.2 hb.2)
    simp only [chronological_marked_readout_succ,ordinalObservedEdges,orderedExactRecording,
      image_union,exact_tape_vertices_edges_cons_option]
    dsimp only [finalHistory]
    rw [show a.1::h.map Prod.fst=(a::h).map Prod.fst from rfl]
    rw [show _ = _ from hF,hPrev,ih (a::h) hIN hL hCN w h2]
    rfl

#print axioms true_critical_visible_edges_decode
end
end JSP960.CriticalQuery.FixedSample
