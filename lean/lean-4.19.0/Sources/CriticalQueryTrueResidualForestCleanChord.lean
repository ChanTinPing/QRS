module

public import CriticalQueryTrueResidualForestInducedConverse
public import CriticalQueryTrueResidualForestChordOdds
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

@[instance_reducible] def forestPositionFintype : (t : ForestShape)→Fintype (ForestPosition t)
  | .nil => inferInstanceAs (Fintype Empty)
  | .cons c s =>
      letI := forestPositionFintype c
      letI := forestPositionFintype s
      inferInstanceAs (Fintype (Unit ⊕ (ForestPosition c ⊕ ForestPosition s)))

instance (t : ForestShape) : Fintype (ForestPosition t) := forestPositionFintype t

theorem forest_position_card (t : ForestShape) :
    Fintype.card (ForestPosition t)=t.mass := by
  induction t with
  | nil => rfl
  | cons c s hc hs =>
    let : Fintype (ForestPosition c) := forestPositionFintype c
    let : Fintype (ForestPosition s) := forestPositionFintype s
    change Fintype.card (Unit ⊕ (ForestPosition c ⊕ ForestPosition s))=_
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_unit,hc,hs,ForestShape.mass]
    omega

def forestChordPairs (t : ForestShape) : Finset (ForestPosition t × ForestPosition t) := by
  classical
  let k := Fintype.equivFin (ForestPosition t)
  exact univ.filter (fun w=>k w.1<k w.2 ∧ ¬forestPosAdj t w.1 w.2)

def forestCleanChord (G : SimpleGraph X) (t : ForestShape) (a : ForestLabeling X t)
    (i j : ForestPosition t) : Prop :=
  G.Adj (forestPosLabel t a i) (forestPosLabel t a j) ∧
    (∀ k,forestPosAdj t j k → forestPosLabel t a i≠forestPosLabel t a k) ∧
    (∀ k,forestPosAdj t i k → forestPosLabel t a j≠forestPosLabel t a k)

theorem forest_clean_chord_symm (G : SimpleGraph X) (t : ForestShape) (a : ForestLabeling X t)
    (i j : ForestPosition t) : forestCleanChord G t a i j ↔ forestCleanChord G t a j i := by
  constructor <;> intro h <;> exact ⟨h.1.symm,h.2.2,h.2.1⟩

def forestCleanChordNumber (G : SimpleGraph X) (t : ForestShape) (a : ForestLabeling X t) : ℕ := by
  classical
  exact ((forestChordPairs t).filter (fun z=>forestCleanChord G t a z.1 z.2)).card

theorem forest_nonedge_clean_of_injective (G : SimpleGraph X) (t : ForestShape) (a : ForestLabeling X t)
    (hI : Function.Injective (forestPosLabel t a)) (i j : ForestPosition t)
    (hE : G.Adj (forestPosLabel t a i) (forestPosLabel t a j)) (hn : ¬forestPosAdj t i j) :
    forestCleanChord G t a i j := by
  refine ⟨hE,?_,?_⟩
  · intro k hk he
    have hh := hI he
    exact hn ((forest_position_adj_symm t _ _).mp (hh.symm ▸ hk))
  · intro k hk he
    exact hn ((hI he).symm ▸ hk)

theorem forest_clean_chord_zero_of_induced (G : SimpleGraph X) (t : ForestShape)
    (a : ForestLabeling X t)
    (hAdj : ∀ i j,G.Adj (forestPosLabel t a i) (forestPosLabel t a j) → forestPosAdj t i j) :
    forestCleanChordNumber G t a=0 := by
  classical
  unfold forestCleanChordNumber
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨i,j⟩ h
  apply ((mem_filter.mp (mem_filter.mp h).1).2.2)
  exact hAdj i j (mem_filter.mp h).2.1

theorem forest_clean_chord_zero_reflects (G : SimpleGraph X) (t : ForestShape)
    (a : ForestLabeling X t) (hI : Function.Injective (forestPosLabel t a))
    (h0 : forestCleanChordNumber G t a=0) :
    ∀ i j,G.Adj (forestPosLabel t a i) (forestPosLabel t a j) → forestPosAdj t i j := by
  classical
  intro i j hE
  by_contra hn
  have hC := forest_nonedge_clean_of_injective G t a hI i j hE hn
  have hi : i≠j := fun he=>G.loopless.irrefl _ (he ▸ hE)
  let e := Fintype.equivFin (ForestPosition t)
  have hNE : e i≠e j := fun he=>hi (e.injective he)
  have hCases := lt_or_gt_of_ne hNE
  have hSet : (forestChordPairs t).filter (fun z=>forestCleanChord G t a z.1 z.2)=∅ :=
    card_eq_zero.mp h0
  cases hCases with
  | inl h =>
    have he : (i,j)∈(forestChordPairs t).filter (fun z=>forestCleanChord G t a z.1 z.2) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h,hn⟩,hC⟩
    rw [hSet] at he
    exact notMem_empty _ he
  | inr h =>
    have he : (j,i)∈(forestChordPairs t).filter (fun z=>forestCleanChord G t a z.1 z.2) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h,fun h=>hn ((forest_position_adj_symm t j i).mp h)⟩,
        (forest_clean_chord_symm G t a i j).mp hC⟩
    rw [hSet] at he
    exact notMem_empty _ he

theorem forest_induced_empty_iff_clean [DecidableEq X] (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (a : ForestLabeling X t) (ha : a∈forestLabelings H G t none) :
    ¬forestBad G t none ∅ a ↔ Function.Injective (forestPosLabel t a) ∧
      forestCleanChordNumber G t a=0 := by
  constructor
  · intro hn
    exact ⟨forest_good_label_injective H G t none ∅ a ha hn,
      forest_clean_chord_zero_of_induced G t a
        (fun i j=>(forest_good_label_adjacency H G t none ∅ a ha hn trivial i j).mp)⟩
  · rintro ⟨hI,h0⟩
    exact forest_induced_no_bad G t none ∅ a hI
      (fun i j=>⟨forest_clean_chord_zero_reflects G t a hI h0 i j,
        forest_legal_map_preserves_edges H G t none a ha i j⟩)
      (fun _=>notMem_empty _) (fun i z hz=>False.elim (notMem_empty _ hz))

end
end JSP960.CriticalQuery.FixedSample
