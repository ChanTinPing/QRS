module

public import CriticalQueryActualLateLayerOrdinals
public import CriticalQueryActualLateGenerationCut
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section

def literalLayerStamp {W : ℕ} (C : LayerOrdinalFIFO) :
    IntegerAction W→Option (ℕ×List ℕ)
  | none => none
  | some k => C.queue.current.head?.map (fun x=>(x,List.range' C.known k.val))

def literalLayerTape {W : ℕ} : List (IntegerAction W)→List (Option (ℕ×List ℕ))
  | [] => []
  | a::h => literalLayerTape h++[literalLayerStamp (layerOrdinalFromCounts h) a]

def literalLayerWidthGood {W : ℕ} (cap : ℕ) : List (IntegerAction W)→Prop
  | [] => True
  | a::h => literalLayerWidthGood cap h ∧
      (active (layerOrdinalFromCounts (a::h)).queue).length≤cap

theorem literal_layer_tape_length {W : ℕ} (h : List (IntegerAction W)) :
    (literalLayerTape h).length=h.length := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [literalLayerTape,ih]

theorem literal_layer_book_on_width {W : ℕ} (C U : ℕ)
    (h : List (IntegerAction W)) (hGood : ordinalCountListGood C h) (hWidth : literalLayerWidthGood U h) :
     ∃ Q : CohortBook (layerOrdinalFromCounts h).queue,
       componentBatches Q=trailingPops [] (literalLayerTape h) ∧ ArchiveWidthCap Q U := by
  induction h with
  | nil => exact ⟨emptyCohortBook,rfl,archiveWidth_empty U⟩
  | cons a h ih =>
    obtain ⟨q,hT,hq⟩:=ih hGood.1 hWidth.1
    let S := layerOrdinalFromCounts h
    have hNow := hWidth.2
    change (active (layerOrdinalStep S a).queue).length≤U at hNow
    cases a with
    | none =>
      let Q := beginCohortBook S.known
      refine ⟨Q,?_,archiveWidth_root _ U hNow⟩
      simp [Q,literalLayerTape,literalLayerStamp,trailingPops,List.foldl_append]
      exact componentBatches_begin _
    | some k =>
      have hG : ordinalCountActionGood (ordinalFromCounts h) C (some k) := hGood.2
      have hFlat := (layer_ordinal_matches_flat_on_good C h hGood.1).2
      have hNe : S.queue.current≠[] := by
        intro he
        have hh : active S.queue=(ordinalFromCounts h).queue := hFlat.1
        rw [(layer_ordinal_empty_iff S).mpr ⟨he,hFlat.2 he⟩] at hh
        exact hG.1 hh.symm
      obtain ⟨x,xs,hx⟩:=List.exists_cons_of_ne_nil hNe
      let born := List.range' S.known k.val
      let Q := recordPop S.queue q x xs born hx
      refine ⟨Q,?_,archiveWidth_record _ q _ _ _ hx U hq hNow⟩
      have hStamp : literalLayerStamp S (some k)=some (x,born) := by simp [literalLayerStamp,hx,born]
      erw [show componentBatches Q=componentBatches q++[(x,born)] from
        componentBatches_recordPop _ q _ _ _ hx,hT]
      simp only [literalLayerTape]
      change _=trailingPops [] (literalLayerTape h++[literalLayerStamp S (some k)])
      rw [hStamp]
      simp [trailingPops,List.foldl_append]

theorem literal_layer_delayed_cut {W : ℕ} (C U s : ℕ) (h : List (IntegerAction W))
    (hGood : ordinalCountListGood C h) (hWidth : literalLayerWidthGood U h) :
    ∃ Q : CohortBook (layerOrdinalFromCounts h).queue,
      ∃ old : List (Option (ℕ×List ℕ)),
        literalLayerTape h=old++(((Q.history.take s).reverse).flatten++Q.scanned).map some ∧
        h.length-old.length≤(s+1)*U ∧ ∀ i,i+(s+1)*U<h.length → i<old.length := by
  obtain ⟨Q,hT,hU⟩:=literal_layer_book_on_width C U h hGood hWidth
  obtain ⟨old,hEq,hLen,hFar⟩:=actual_archive_late_generation_cut Q (literalLayerTape h) s U hT hU
  rw [literal_layer_tape_length] at hLen hFar
  exact ⟨Q,old,hEq,hLen,hFar⟩

#print axioms literal_layer_delayed_cut
end
end JSP960.CriticalQuery.FixedSample
