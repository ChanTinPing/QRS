module

public import CriticalQueryActualLateLayerOrdinals
public import CriticalQueryActualLateAdmissibleStep
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def mapLayerQueue {X Y : Type*} (f : X→Y) (C : Queue X) : Queue Y :=
  ⟨C.generation,C.current.map f,C.next.map f⟩

theorem map_layer_queue_after_pop {X Y : Type*} (f : X→Y) (C : Queue X) (B : List X) :
    mapLayerQueue f (afterPop C B)=afterPop (mapLayerQueue f C) (B.map f) := by
  obtain ⟨g,cs,ns⟩:=C
  cases cs with
  | nil => simp [afterPop,mapLayerQueue]
  | cons x xs => cases xs <;> simp [afterPop,mapLayerQueue,List.map_append]

def literalLayerAlignment (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W : ℕ) (d : V) (h : List (IntegerAction W×OrderedArrival W V)) : Prop :=
  mapLayerQueue (fun i=>(chronologicalOrderedBirths h).getD i d)
    (layerOrdinalFromCounts (h.map Prod.fst)).queue=(orderedFineCursor G T W h).state.queue

theorem literal_late_layer_alignment_step
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W) (z : OrderedArrival W V)
    (hi : literalLatePhysicalInvariant G Wh T W d h)
    (hGood : ordinalCountListGood Wh.cap (h.map Prod.fst))
    (hNow : literalLayerAlignment G T W d h)
    (hStep : LiteralLatePhysicalStep G W (orderedFineCursor G T W h).state a z
      (orderedFineCursor G T W ((a,z)::h)).state) :
    literalLayerAlignment G T W d ((a,z)::h) := by
  let S := (orderedFineCursor G T W h).state
  let old := chronologicalOrderedBirths h
  let C := layerOrdinalFromCounts (h.map Prod.fst)
  let A := ordinalFromCounts (h.map Prod.fst)
  have hQ := (layer_ordinal_matches_flat_on_good Wh.cap (h.map Prod.fst) hGood).2.1
  change active C.queue=A.queue at hQ
  have hAl := (layer_ordinal_matches_flat_on_good Wh.cap (h.map Prod.fst) hGood).1
  have hSize : C.known=old.length := hAl.trans hi.1.aligned.1
  have hOrd : ordinalInvariant A := ordinal_from_counts_invariant _
  change mapLayerQueue (fun i=>old.getD i d) C.queue=S.queue at hNow
  change mapLayerQueue (fun i=>(old++orderedArrivalBirthList z).getD i d)
    (layerOrdinalStep C a).queue=(orderedFineCursor G T W ((a,z)::h)).state.queue
  generalize he : (orderedFineCursor G T W ((a,z)::h)).state=U at hStep ⊢
  change LiteralLatePhysicalStep G W S a z U at hStep
  cases hStep with
  | restart x hX hx =>
    have hChild := indexed_appended_births old [x] d
    simp only [List.length_singleton,List.range'_one,List.map_cons,List.map_nil,List.cons.injEq,true_and] at hChild
    have heC : (old++[x]).getD C.known d=x := hSize.symm ▸ hChild.1
    simp only [orderedArrivalBirthList,layerOrdinalStep,actualRestart,afterRestart,
      mapLayerQueue,List.map_cons,List.map_nil,heC]
  | pop x xs k u hx hA =>
    let B := drawnOrderList k.val u
    have hB : B.length=k.val := (ordered_draw_admissible_geometry _ _ _ hA).2.1
    have hPreserve (L : List ℕ) (hN : ∀ i∈L,i∈active C.queue) :
        L.map (fun i=>(old++B).getD i d)=L.map (fun i=>old.getD i d) := by
      apply old_ordinal_labels_do_not_move L old B d
      intro i hi
      have hm := hN i hi
      rw [hQ] at hm
      exact hSize.symm ▸ hAl ▸ hOrd.1 i hm
    have hmQueue : mapLayerQueue (fun i=>(old++B).getD i d) C.queue=
        mapLayerQueue (fun i=>old.getD i d) C.queue := by
      unfold mapLayerQueue
      rw [hPreserve C.queue.current (fun i hi=>List.mem_append_left _ hi),
        hPreserve C.queue.next (fun i hi=>List.mem_append_right _ hi)]
    have hmBorn : (List.range' C.known k.val).map (fun i=>(old++B).getD i d)=B := by
      rw [hSize,←hB,indexed_appended_births]
    have hPayload : orderedArrivalBirthList (orderedChildPayload k u)=B := rfl
    rw [hPayload]
    change mapLayerQueue (fun i=>(old++B).getD i d)
       (afterPop C.queue (List.range' C.known k.val))=afterPop S.queue B
    rw [map_layer_queue_after_pop,hmQueue,hNow,hmBorn]

theorem literal_late_layer_alignment_on_support
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (n : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hi : literalLatePhysicalInvariant G Wh T W d h) (hK : h.length+n≤Wh.K)
    (hGood : ordinalCountListGood Wh.cap (h.map Prod.fst))
    (hAlign : literalLayerAlignment G T W d h)
    (hw : 0<(pathLaw (orderedLiftKernel G T W
      (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r))) h n).mass w) :
    literalLayerAlignment G T W d (finalHistory n h w) := by
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let K := orderedLiftKernel G T W L
  induction n generalizing h with
  | zero => exact hAlign
  | succ n ih =>
    have hLen : h.length<Wh.K := by omega
    change 0<(K h).mass w.1*(pathLaw K (w.1::h) n).mass w.2 at hw
    have hw1 := pos_of_mul_pos_left hw ((pathLaw K (w.1::h) n).nonneg _)
    have hw2 := pos_of_mul_pos_right hw ((K h).nonneg _)
    let M := orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h))
    change 0<(L (h.map Prod.fst)).mass w.1.1*(M w.1.1).mass w.1.2 at hw1
    have ha := pos_of_mul_pos_left hw1 ((M w.1.1).nonneg _)
    have hz := pos_of_mul_pos_right hw1 ((L (h.map Prod.fst)).nonneg _)
    have hA := literal_reference_support_good Wh.r Wh.cap p hp hp1 (h.map Prod.fst) w.1.1 ha
    have hF := pair_replay_ledger_forces_feasible G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B 0 h w.1.1
      hi.1 hA hLen Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh (fun _=>Nat.cast_nonneg _) Wh.hostSize
    have hi' := actual_literal_late_physical_invariant_step G Wh T W d p hp hp1 h w.1.1 w.1.2 hi hLen ha hz
    have hTail : (w.1::h).length+n≤Wh.K := by simp only [List.length_cons]; omega
    have hs := physical_late_positive_admissible_step G T W 0 _ h w.1.1 w.1.2 hF hz
    have hR := literal_late_layer_alignment_step G Wh T W d h w.1.1 w.1.2 hi hGood hAlign hs
    exact ih (w.1::h) w.2 hi' hTail ⟨hGood,hA⟩ hR hw2

#print axioms literal_late_layer_alignment_on_support
end
end JSP960.CriticalQuery.FixedSample
