module

public import CriticalQueryTrueResidualForestChordRerootFull
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- Exact count in the genuine root/child/sibling fiber with predicates on
either child family. There is no replacement by independent labels:
only the already separated components are products after fixing the root. -/
theorem forest_labelings_filtered_card_rec (H : Finset X) (G : SimpleGraph X)
    (c s : ForestShape) (p : Option X)
    (L : X→ForestLabeling X c→Prop) (R : X→ForestLabeling X s→Prop)
    [∀ x, DecidablePred (L x)] [∀ x, DecidablePred (R x)] :
    ((forestLabelings H G (.cons c s) p).filter (fun a=>L a.1 a.2.1 ∧ R a.1 a.2.2)).card =
      ∑ x∈forestAllowed H G p,
        ((forestLabelings H G c (some x)).filter (L x)).card *
        ((forestLabelings H G s p).filter (R x)).card := by
  classical
  let embed := fun x : X =>
    (⟨fun a=> (x,a),fun _ _ h=>congrArg Prod.snd h⟩ :
      (ForestLabeling X c × ForestLabeling X s) ↪ ForestLabeling X (.cons c s))
  let S := fun x=> (((forestLabelings H G c (some x)).filter (L x)).product
    ((forestLabelings H G s p).filter (R x))).map (embed x)
  have hS : (forestLabelings H G (.cons c s) p).filter (fun a=>L a.1 a.2.1 ∧ R a.1 a.2.2) =
      (forestAllowed H G p).biUnion S := by
    ext a
    rcases a with ⟨x,b,d⟩
    erw [mem_filter,forest_labelings_mem_cons,mem_biUnion]
    constructor
    · rintro ⟨⟨hx,hb,hd⟩,hl,hr⟩
      exact ⟨x,hx,mem_map.mpr ⟨(b,d),mem_product.mpr
        ⟨mem_filter.mpr ⟨hb,hl⟩,mem_filter.mpr ⟨hd,hr⟩⟩,rfl⟩⟩
    · rintro ⟨y,hy,h⟩
      obtain ⟨⟨b',d'⟩,hh,eq⟩ := mem_map.mp h
      change (y,b',d')=(x,b,d) at eq
      cases eq
      obtain ⟨hl,hr⟩ := mem_product.mp hh
      obtain ⟨hb,hl⟩ := mem_filter.mp hl
      obtain ⟨hd,hr⟩ := mem_filter.mp hr
      exact ⟨⟨hy,hb,hd⟩,hl,hr⟩
  rw [hS,card_biUnion]
  · apply sum_congr rfl
    intro x hx
    simp [S]
  · intro a ha b hb hab
    change Disjoint (S a) (S b)
    rw [disjoint_left]
    intro z hz hzb
    obtain ⟨u,hu,hea⟩ := mem_map.mp hz
    obtain ⟨v,hv,heb⟩ := mem_map.mp hzb
    exact hab (congrArg (fun z : ForestLabeling X (.cons c s)=>z.1) (hea.trans heb.symm))

end
end JSP960.CriticalQuery.FixedSample
