module

public import CriticalQueryActualLateLayerDepth
public import CriticalQueryActualLatePhysicalInvariant
public import CriticalQueryActualOrdinalBalls
public import Mathlib.Order.Interval.Finset.Fin
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable FIFO
noncomputable section

def lateOrdinalOldSlots {W : ℕ} (r radius : ℕ) (h : List (IntegerAction W)) :
    Finset (Fin r) :=
  let F := ordinalFromCounts h
  let p := ordinalPopCount h
  univ.filter (fun y=>p<y.val ∧ y.val<F.known ∧ y.val∉ordinalClosedBall F radius p)

/-- Both endpoints are ordinal positions: the first is the birth rank
inside this batch; the second is the global discovery rank of an old
active vertex other than the scheduled parent. -/
def lateOrdinalSurplusMask {W : ℕ} (r depth radius : ℕ) (h : List (IntegerAction W)) :
    IntegerAction W→Finset (Fin (W+3)×Fin r)
  | none=>∅
  | some m=>
    if depth≤(layerOrdinalFromCounts h).queue.generation then
      (Iio m).product (lateOrdinalOldSlots r radius h)
    else ∅

theorem literal_mask_old_slots_card_bound {W : ℕ} (r radius : ℕ) (h : List (IntegerAction W))
    (hQ : ordinalQueueSuffix (ordinalFromCounts h) (ordinalPopCount h)) :
    (lateOrdinalOldSlots r radius h).card≤(ordinalFromCounts h).queue.length := by
  let F := ordinalFromCounts h
  let p := ordinalPopCount h
  let S := lateOrdinalOldSlots r radius h
  have hh : S.map Fin.valEmbedding ⊆ F.queue.toFinset := by
    intro z hz
    obtain ⟨y,hy,rfl⟩:=mem_map.mp hz
    have hY : p<y.val ∧ y.val<F.known ∧ y.val∉ordinalClosedBall F radius p :=
      (mem_filter.mp hy).2
    have hq : F.queue=List.range' p (F.known-p) := hQ.2
    rw [List.mem_toFinset,hq,List.mem_range'_1]
    change p≤y.val ∧ y.val<p+(F.known-p)
    have hP : p≤F.known := hQ.1
    omega
  calc
    S.card=(S.map Fin.valEmbedding).card := (card_map _).symm
    _≤F.queue.toFinset.card := card_le_card hh
    _≤F.queue.length := List.toFinset_card_le _

theorem literal_surplus_mask_card_bound {W : ℕ} (r depth radius cap B : ℕ)
    (h : List (IntegerAction W)) (a : IntegerAction W)
    (hQ : ordinalQueueSuffix (ordinalFromCounts h) (ordinalPopCount h))
    (hWidth : (ordinalFromCounts h).queue.length≤B)
    (hCap : ordinalCountActionGood (ordinalFromCounts h) cap a) :
    (lateOrdinalSurplusMask r depth radius h a).card≤cap*B := by
  cases a with
  | none => simp [lateOrdinalSurplusMask]
  | some m =>
    by_cases hg : depth≤(layerOrdinalFromCounts h).queue.generation
    · simp only [lateOrdinalSurplusMask,ite_eq_left hg]
      change (Iio m ×ˢ lateOrdinalOldSlots r radius h).card≤cap*B
      rw [card_product,Fin.card_Iio]
      exact Nat.mul_le_mul hCap.2 ((literal_mask_old_slots_card_bound r radius h hQ).trans hWidth)
    · simp [lateOrdinalSurplusMask,hg]

theorem literal_surplus_mask_positional {W : ℕ} (r depth radius : ℕ)
    (h : List (IntegerAction W)) (m : Fin (W+3)) (e : Fin (W+3)×Fin r)
    (he : e∈lateOrdinalSurplusMask r depth radius h (some m)) :
    e.1<m ∧ ordinalPopCount h<e.2.val ∧ e.2.val<(ordinalFromCounts h).known ∧
      e.2.val∉ordinalClosedBall (ordinalFromCounts h) radius (ordinalPopCount h) ∧
      depth≤(layerOrdinalFromCounts h).queue.generation := by
  by_cases hg : depth≤(layerOrdinalFromCounts h).queue.generation
  · simp only [lateOrdinalSurplusMask,ite_eq_left hg] at he
    change e∈Iio m ×ˢ lateOrdinalOldSlots r radius h at he
    obtain ⟨hm,hOld⟩:=mem_product.mp he
    have hp := (mem_filter.mp hOld).2
    exact ⟨mem_Iio.mp hm,hp.1,hp.2.1,hp.2.2,hg⟩
  · simp [lateOrdinalSurplusMask,hg] at he

theorem literal_masked_old_slot_is_active {W : ℕ} (r depth radius : ℕ)
    (h : List (IntegerAction W)) (m : Fin (W+3)) (e : Fin (W+3)×Fin r)
    (hQ : ordinalQueueSuffix (ordinalFromCounts h) (ordinalPopCount h))
    (he : e∈lateOrdinalSurplusMask r depth radius h (some m)) :
    e.2.val∈(ordinalFromCounts h).queue := by
  have hp := literal_surplus_mask_positional r depth radius h m e he
  rw [hQ.2,List.mem_range'_1]
  have hx := hQ.1
  omega

#print axioms literal_surplus_mask_card_bound
end
end JSP960.CriticalQuery.FixedSample

