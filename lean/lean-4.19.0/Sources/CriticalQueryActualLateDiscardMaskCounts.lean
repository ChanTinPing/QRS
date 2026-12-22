module

public import CriticalQueryActualLateVisibleMask
public import CriticalQueryActualLateShallowPopRows
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable FIFO
noncomputable section

def lateDiscardedOrdinalPositions {W : ℕ} (r depth radius : ℕ) (h : List (IntegerAction W))
    (a : IntegerAction W) : Finset (Fin (W+3)×Fin r) :=
  lateOrdinalSurplusMask r 0 0 h a \ lateOrdinalSurplusMask r depth radius h a

theorem old_mask_far_slots_nested {W : ℕ} (r radius : ℕ) (h : List (IntegerAction W)) :
    lateOrdinalOldSlots r radius h⊆lateOrdinalOldSlots r 0 h := by
  intro i hi
  have hd := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,hd.1,hd.2.1,fun he=>hd.2.2
    (ordinal_closed_ball_mono _ (Nat.zero_le radius) _ he)⟩

theorem late_ordinal_surplus_mask_nested {W : ℕ} (r depth radius : ℕ) (h : List (IntegerAction W))
    (a : IntegerAction W) :
    lateOrdinalSurplusMask r depth radius h a⊆lateOrdinalSurplusMask r 0 0 h a := by
  cases a with
  | none => exact Subset.rfl
  | some m =>
    by_cases hg : depth≤(layerOrdinalFromCounts h).queue.generation
    · simp only [lateOrdinalSurplusMask,ite_eq_left hg,Nat.zero_le,ite_true]
      exact product_subset_product Subset.rfl (old_mask_far_slots_nested r radius h)
    · simp [lateOrdinalSurplusMask,hg]

theorem literal_discarded_deep_mask_card {W : ℕ} (r depth radius cap : ℕ) (h : List (IntegerAction W))
    (m : Fin (W+3)) (hg : depth≤(layerOrdinalFromCounts h).queue.generation)
    (hc : m.val≤cap) (hCap : ordinalCapInvariant (ordinalFromCounts h) cap) :
    (lateDiscardedOrdinalPositions r depth radius h (some m)).card≤cap*(cap+2)^radius := by
  let F := ordinalFromCounts h
  let p := ordinalPopCount h
  let U := (univ : Finset (Fin r)).filter (fun y=>y.val∈ordinalClosedBall F radius p)
  have hSub : lateDiscardedOrdinalPositions r depth radius h (some m)⊆Iio m ×ˢ U := by
    intro e he
    obtain ⟨ha,hb⟩:=mem_sdiff.mp he
    simp only [lateOrdinalSurplusMask,Nat.zero_le,ite_true] at ha
    simp only [lateOrdinalSurplusMask,ite_eq_left hg] at hb
    have hap := mem_product.mp ha
    refine mem_product.mpr ⟨hap.1,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    apply Classical.byContradiction
    intro hs
    apply hb
    refine mem_product.mpr ⟨hap.1,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact ⟨(mem_filter.mp hap.2).2.1,(mem_filter.mp hap.2).2.2.1,hs⟩
  have hU : U.card≤(cap+2)^radius := by
    calc
      _=(U.map Fin.valEmbedding).card := (card_map _).symm
      _≤(ordinalClosedBall F radius p).card := by
        apply card_le_card
        intro z hz
        obtain ⟨e,ha,rfl⟩:=mem_map.mp hz
        exact (mem_filter.mp ha).2
      _≤_ := ordinal_closed_ball_card F cap hCap radius p
  apply (card_le_card hSub).trans
  rw [card_product,Fin.card_Iio]
  exact Nat.mul_le_mul hc hU

theorem literal_discarded_mask_card_bound {W : ℕ} (r depth radius cap U : ℕ)
    (h : List (IntegerAction W)) (a : IntegerAction W)
    (hGood : ordinalCountListGood cap h)
    (hCap : ordinalCapInvariant (ordinalFromCounts h) cap)
    (hWidth : (ordinalFromCounts h).queue.length≤U)
    (hAction : ordinalCountActionGood (ordinalFromCounts h) cap a) :
    (lateDiscardedOrdinalPositions r depth radius h a).card≤
      (if a.isSome ∧ (layerOrdinalFromCounts h).queue.generation<depth then cap*U else 0)+
        cap*(cap+2)^radius := by
  cases a with
  | none => simp [lateDiscardedOrdinalPositions,lateOrdinalSurplusMask]
  | some m =>
    by_cases hg : depth≤(layerOrdinalFromCounts h).queue.generation
    · simpa [not_lt_of_ge hg] using literal_discarded_deep_mask_card r depth radius cap h m hg hAction.2 hCap
    · have hh := literal_surplus_mask_card_bound r 0 0 cap U h (some m)
        (ordinal_count_good_yields_queue_suffix cap h hGood) hWidth hAction
      have hz := (card_le_card (sdiff_subset :
        lateDiscardedOrdinalPositions r depth radius h (some m)⊆lateOrdinalSurplusMask r 0 0 h (some m))).trans hh
      simp only [Option.isSome_some,true_and,ite_eq_left (Nat.lt_of_not_ge hg)]
      exact hz.trans (Nat.le_add_right _ _)

#print axioms literal_discarded_mask_card_bound
end
end JSP960.CriticalQuery.FixedSample

