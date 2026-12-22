module

public import CriticalQueryTrueResidualForestChordStepMix
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

def forestPosChildWidth : (t : ForestShape)→ForestPosition t→ℕ
  | .nil, x => nomatch x
  | .cons c _, .inl _ => c.width
  | .cons c _, .inr (.inl x) => forestPosChildWidth c x
  | .cons _ s, .inr (.inr x) => forestPosChildWidth s x

theorem forest_max_width_iff_child_width (t : ForestShape) (b : ℕ) :
    t.maxWidth≤b ↔ t.width≤b ∧ ∀ x,forestPosChildWidth t x≤b := by
  induction t with
  | nil =>
    constructor
    · intro h
      exact ⟨h,fun x=>nomatch x⟩
    · exact And.left
  | cons c s hc hs =>
    rw [ForestShape.maxWidth,max_le_iff,max_le_iff,hc,hs]
    constructor
    · rintro ⟨hr,⟨hwc,hc⟩,hws,hs⟩
      exact ⟨hr,fun x=>match x with
        | .inl _ => hwc
        | .inr (.inl x) => hc x
        | .inr (.inr x) => hs x⟩
    · rintro ⟨hr,h⟩
      have ht := hr
      change s.width+1≤b at ht
      exact ⟨hr,⟨h (.inl ()),fun i=>h (.inr (.inl i))⟩,
        by omega,fun i=>h (.inr (.inr i))⟩

local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem forest_pos_adj_degree (t : ForestShape) (x : ForestPosition t) :
    (∑ y : ForestPosition t, if forestPosAdj t x y then (1:ℕ) else 0) =
      forestPosChildWidth t x + (if forestPosRoot t x then 0 else 1) := by
  let bit (P : Prop) : ℕ := if P then 1 else 0
  let miss (P : Prop) : ℕ := if P then 0 else 1
  have bf : bit False = 0 := ite_eq_right id
  have mt : miss True = 0 := ite_eq_left trivial
  have mf : miss False = 1 := ite_eq_right id
  have roots (u : ForestShape) : (∑ y,bit (forestPosRoot u y)) = u.width := forest_root_pos_card u
  change (∑ y : ForestPosition t,bit (forestPosAdj t x y)) = forestPosChildWidth t x + miss (forestPosRoot t x)
  induction t with
  | nil => exact nomatch x
  | cons c s hc hs =>
    rcases x with u|(x|x)
    · change (∑ y : Unit ⊕ (ForestPosition c ⊕ ForestPosition s),
        bit (forestPosAdj (.cons c s) (.inl u) y))=_
      simp only [Fintype.sum_sum_type,forestPosAdj,bf,sum_const_zero,
        zero_add,add_zero,roots,forestPosChildWidth,forestPosRoot,mt]
    · change (∑ y : Unit ⊕ (ForestPosition c ⊕ ForestPosition s),
        bit (forestPosAdj (.cons c s) (.inr (.inl x)) y))=_
      simp only [Fintype.sum_sum_type,Fintype.sum_unique,forestPosAdj,bf,sum_const_zero,
        add_zero,hc,forestPosChildWidth,forestPosRoot,mf]
      by_cases h : forestPosRoot c x
      · simp [bit,miss,h,Nat.add_comm]
      · simp [bit,miss,h,Nat.add_comm]
    · change (∑ y : Unit ⊕ (ForestPosition c ⊕ ForestPosition s),
        bit (forestPosAdj (.cons c s) (.inr (.inr x)) y))=_
      simp only [Fintype.sum_sum_type,forestPosAdj,bf,sum_const_zero,
        zero_add,hs,forestPosChildWidth,forestPosRoot]

/-- Re-rooting or otherwise reordering an actual tree does not convert
its bound on local offspring into a bound on the component size.
Each newly oriented child row costs at most one extra slot. -/
theorem forest_top_reroot_width (c d : ForestShape) (b : ℕ)
    (E : ForestPosition (ForestTop c) ≃ ForestPosition (ForestTop d))
    (hE : ∀ i j, forestPosAdj (ForestTop c) i j ↔ forestPosAdj (ForestTop d) (E i) (E j))
    (hb : c.maxWidth≤b) : d.maxWidth≤b+1 := by
  have ht : (ForestTop c).maxWidth≤b+1 := by
    change max (1+0) (max c.maxWidth 0)≤b+1
    omega
  have hchild : ∀ x : ForestPosition (ForestTop c),forestPosChildWidth (ForestTop c) x≤b := by
    have hb' := (forest_max_width_iff_child_width c b).mp hb
    rintro (u|(x|x))
    · exact hb'.1
    · exact hb'.2 x
    · exact nomatch x
  have hd : ∀ y : ForestPosition (ForestTop d),forestPosChildWidth (ForestTop d) y≤b+1 := by
    intro y
    let x := E.symm y
    have he : (∑ j : ForestPosition (ForestTop c),if forestPosAdj (ForestTop c) x j then (1:ℕ) else 0) =
        ∑ j : ForestPosition (ForestTop d),if forestPosAdj (ForestTop d) y j then (1:ℕ) else 0 := by
      apply Fintype.sum_equiv E
      intro j
      have hxy : E x=y := E.apply_symm_apply y
      simp only [hxy,hE x j]
    rw [forest_pos_adj_degree,forest_pos_adj_degree] at he
    have hu := hchild x
    split at he <;> split at he <;> omega
  exact (forest_max_width_iff_child_width d (b+1)).mpr
    ⟨hd (.inl ()),fun i=>hd (.inr (.inl i))⟩

end
end JSP960.CriticalQuery.FixedSample
