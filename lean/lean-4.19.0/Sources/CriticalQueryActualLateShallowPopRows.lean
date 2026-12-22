module

public import CriticalQueryActualLateShallowOrdinals
public import CriticalQueryActualOrdinalSuffix
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable FIFO
noncomputable section

theorem ordinal_count_good_yields_queue_suffix {W : ℕ} (cap : ℕ)
    (h : List (IntegerAction W)) (hh : ordinalCountListGood cap h) :
    ordinalQueueSuffix (ordinalFromCounts h) (ordinalPopCount h) := by
  induction h with
  | nil => simp [ordinalQueueSuffix,ordinalFromCounts,ordinalPopCount]
  | cons a h ih =>
    cases a with
    | none => exact actual_ordinal_queue_suffix_step _ _ _ none (ih hh.1) hh.2
    | some m => exact actual_ordinal_queue_suffix_step _ _ _ (some m) (ih hh.1) hh.2

/-- Under a valid pop, the literal older than no other active vertex is
exactly the number of previous pops. It belongs to the first cohort. -/
theorem frozen_pop_parent_depth {W : ℕ} (cap : ℕ) (h : List (IntegerAction W))
    (hh : ordinalCountListGood cap h) (hLive : (ordinalFromCounts h).queue≠[]) :
    frozenBirthOrdinalDepth h (ordinalPopCount h)=(layerOrdinalFromCounts h).queue.generation := by
  let F := ordinalFromCounts h
  let L := layerOrdinalFromCounts h
  let p := ordinalPopCount h
  have hQ := ordinal_count_good_yields_queue_suffix cap h hh
  have hH := actual_ordinal_queue_head hQ hLive
  have hFlat := (layer_ordinal_matches_flat_on_good cap h hh).2.1
  have hNon : L.queue.current≠[] := by
    intro hN
    change (layerOrdinalFromCounts h).queue.current=[] at hN
    have hY := (layer_ordinal_matches_flat_on_good cap h hh).2.2 hN
    exact hLive (by rw [←hFlat]; simp [active,hN,hY])
  obtain ⟨x,xs,hX⟩:=List.exists_cons_of_ne_nil hNon
  change (layerOrdinalFromCounts h).queue.current=x::xs at hX
  rw [←hFlat,active,hX,List.cons_append,List.head?_cons] at hH
  have he := Option.some.inj hH
  exact (frozen_birth_depth_correct cap h hh).2.1 _ (by simp [hX,he])

def frozenShallowPopRows {W : ℕ} (depth : ℕ) : List (IntegerAction W)→ℕ
  | []=>0
  | none::h=>frozenShallowPopRows depth h
  | some _::h=>frozenShallowPopRows depth h+
    (if (layerOrdinalFromCounts h).queue.generation<depth then 1 else 0)

theorem frozen_shallow_pop_rows_eq_card {W : ℕ} (cap depth : ℕ)
    (h : List (IntegerAction W)) (hg : ordinalCountListGood cap h) :
    frozenShallowPopRows depth h=
      ((range (ordinalPopCount h)).filter (fun x=>frozenBirthOrdinalDepth h x<depth)).card := by
  induction h with
  | nil => simp [frozenShallowPopRows,ordinalPopCount]
  | cons a h ih =>
    let F := ordinalFromCounts h
    let L := layerOrdinalFromCounts h
    let p := ordinalPopCount h
    have hQ := ordinal_count_good_yields_queue_suffix cap h hg.1
    have hSize : L.known=F.known := (layer_ordinal_matches_flat_on_good cap h hg.1).1
    have hOld : ∀ x<p,frozenBirthOrdinalDepth (a::h) x=frozenBirthOrdinalDepth h x := by
      intro x hx
      have ht : x<L.known := hSize.symm ▸ hx.trans_le hQ.1
      exact frozen_birth_depth_old h a x ht
    have hp : (range p).filter (fun x=>frozenBirthOrdinalDepth (a::h) x<depth)=
      (range p).filter (fun x=>frozenBirthOrdinalDepth h x<depth) := by
      ext x
      simp only [mem_filter,mem_range]
      by_cases hxp : x<p
      · rw [hOld x hxp]
      · simp [hxp]
    cases a with
    | none =>
      change frozenShallowPopRows depth h=((range p).filter (fun x=>frozenBirthOrdinalDepth (none::h) x<depth)).card
      rw [hp]
      exact ih hg.1
    | some m =>
      have hLive : F.queue≠[] := hg.2.1
      have hpF : p<F.known := by
        by_contra hNon
        have hN : F.known-p=0 := by omega
        exact hLive (by rw [hQ.2,hN]; simp)
      have hP : (layerOrdinalFromCounts h).queue.generation=frozenBirthOrdinalDepth (some m::h) p := by
        apply Eq.trans (frozen_pop_parent_depth cap h hg.1 hLive).symm
        exact (frozen_birth_depth_old h (some m) p (hSize.symm ▸ hpF)).symm
      change frozenShallowPopRows depth h+(if (layerOrdinalFromCounts h).queue.generation<depth
        then 1 else 0)=((range (p+1)).filter (fun x=>frozenBirthOrdinalDepth (some m::h) x<depth)).card
      rw [hP,range_add_one,filter_insert,hp,ih hg.1]
      split
      · rw [card_insert_of_notMem]
        simp
      · simp [p]

theorem frozen_shallow_pop_rows_bound {W : ℕ} (cap depth : ℕ)
    (h : List (IntegerAction W)) (hg : ordinalCountListGood cap h)
    (hCap : ordinalCapInvariant (ordinalFromCounts h) cap) :
    frozenShallowPopRows depth h≤ordinalCountRestarts h*(cap+2)^depth := by
  rw [frozen_shallow_pop_rows_eq_card cap depth h hg]
  apply le_trans _ (frozen_ordinal_shallow_card cap h hg hCap depth)
  apply card_le_card
  intro x hx
  obtain ⟨hx,hD⟩:=mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hx).trans_le
    (ordinal_count_good_yields_queue_suffix cap h hg).1),Nat.le_of_lt hD⟩

#print axioms frozen_shallow_pop_rows_bound
end
end JSP960.CriticalQuery.FixedSample

