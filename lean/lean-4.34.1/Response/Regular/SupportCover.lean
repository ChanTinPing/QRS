module

public import Response.Regular.SupportData
public import Response.Regular.WitnessSum
@[expose] public section

open Finset Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {S V C U : Type} {d : ℕ} [LinearOrder C] [Fintype U] [DecidableEq U]
namespace SupportData
variable {G : Net S V} {m : S → Option C} {h : V → Option C}
    {u : U → V} {f : U × Fin d → S} {a b : U → C} (D : SupportData G m h u f a b)
include D

theorem covers : recorded G m f a b ∈ coveredProposals a b d := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),fun v => ?_⟩
  obtain ⟨i,hi⟩ := D.first v
  let F := recorded G m f a b
  let L := F.filter fun e => markL e = v
  let R := F.filter fun e => markR e = v
  change 2 ≤ L.card + R.card
  by_cases hm : m (f (v,i)) = some (a v)
  · obtain ⟨j,hj,ne⟩ := D.again hi hm
    let P := L.image sockL ∪ R.image sockR
    have hit (t : Fin d) (ht : selectSlot G m f b (v,t)) : (v,t) ∈ P := by
      obtain ⟨e,he,h|⟨dbl,h⟩⟩ := D.appears ht
      · exact mem_union_left _ (mem_image.mpr ⟨e,mem_filter.mpr
          ⟨he,congrArg Prod.fst h⟩,h⟩)
      · have r : markR e = (sockR e).1 := by simp [markR,sockR,dbl]
        exact mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr
          ⟨he,r.trans (congrArg Prod.fst h)⟩,h⟩)
    have l : 1 < P.card := one_lt_card.mpr ⟨(v,j),hit j hj,(v,i),hit i hi,
      fun e => ne (congrArg Prod.snd e)⟩
    exact (show 2 ≤ P.card from l).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  · obtain ⟨e,he,h|⟨dbl,h⟩⟩ := D.appears hi
    · obtain ⟨opt,_,pair,both,_⟩ := mem_filter.mp he
      have l : markL e = v := congrArg Prod.fst h
      have single : e.1 ≠ true := by
        intro dbl
        have s := both.mp dbl
        unfold selectSlot at s
        rw [← pair,G.turn,h] at s
        apply hm
        have t : a (markL e) = b (sockR e).1 := (mem_filter.mp opt).2.2 dbl
        rw [l] at t
        exact s.trans (congrArg some t.symm)
      have r : markR e = v := by simpa [markR,single,markL] using l
      exact Nat.add_le_add (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,l⟩⟩)
        (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,r⟩⟩)
    · obtain ⟨opt,sel,pair,_,_⟩ := mem_filter.mp he
      unfold selectSlot at sel
      rw [pair,h] at sel
      have t : a (sockR e).1 = b (sockL e).1 := (mem_filter.mp opt).2.1
      rw [h] at t
      exact (hm (sel.trans (congrArg some t.symm))).elim

end SupportData
end Response.Regular
