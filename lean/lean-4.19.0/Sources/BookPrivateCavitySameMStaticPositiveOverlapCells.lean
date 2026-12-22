module


public import BookPrivateCavitySameMStaticPositiveAttach
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V U W : Type*} [DecidableEq V] [DecidableEq U] [DecidableEq W]

theorem positiveAttach_intersection_capacity (E F : Finset (V×V)) (Old Right : Finset V) (a : V)
    (ha : a∈Old ∩ Right) (hFirst : ∀ e∈F,e.2≠a)
    (hIndeg : ∀ v, (F.filter (fun e=>e.2=v)).card≤2)
    (hOld : ∀ e∈E,e.2∈Old) (hRight : ∀ e∈F,e.2∈Right) :
    E.card+F.card-2*((Old∩Right).card-1) ≤ (E∪positiveFreshAttach F Old).card := by
  classical
  let R := Old∩Right
  have hF : positiveFreshAttach F R=positiveFreshAttach F Old := by
    ext x
    simp only [positiveFreshAttach,Finset.mem_filter, R,Finset.mem_inter]
    constructor
    · rintro ⟨hx,hn⟩
      exact ⟨hx,fun hi=>hn ⟨hi,hRight x hx⟩⟩
    · rintro ⟨hx,he⟩
      exact ⟨hx,fun hh=>he hh.1⟩
  have hDis : Disjoint E (positiveFreshAttach F Old) := Finset.disjoint_left.mpr
    (fun e he hf=> (Finset.mem_filter.mp hf).2 (hOld e he))
  rw [Finset.card_union_of_disjoint hDis]
  have h := positiveAttach_deleted_le F R a ha hFirst hIndeg
  rw [hF] at h
  change F.card-(positiveFreshAttach F Old).card≤2*((Old∩Right).card-1) at h
  omega

abbrev positiveEmbOverlapCell
    (S : Finset W) (p : {z // z∈S}→U) :=
  {h : (U↪V)×(W↪V) // ∀ z : {z // z∈S},h.2 z.1=h.1 (p z)}

omit [DecidableEq V] in
theorem positiveEmb_overlapCell_card [Fintype U] [Fintype W] [Fintype V]
    (S : Finset W) (p : {z // z∈S}→U) :
    letI : Fintype (positiveEmbOverlapCell (V:=V) S p) := Fintype.ofFinite _
    Fintype.card (positiveEmbOverlapCell (V:=V) S p) ≤
      (Fintype.card V)^(Fintype.card U+Fintype.card W-S.card) := by
  classical
  let : Fintype (positiveEmbOverlapCell (V:=V) S p) := Fintype.ofFinite _
  let Ψ := fun h : positiveEmbOverlapCell (V:=V) S p =>
    ((h.1.1 : U→V),fun z : {z : W // z∈((Finset.univ : Finset W)\S)}=>h.1.2 z.1)
  have hΨ : Function.Injective Ψ := by
    intro f g hfg
    have h1 : f.1.1=g.1.1 := Function.Embedding.ext (fun x=>congrFun (congrArg Prod.fst hfg) x)
    apply Subtype.ext
    apply Prod.ext h1
    apply Function.Embedding.ext
    intro z
    by_cases hz : z∈S
    · have hf := f.2 ⟨z,hz⟩
      have hg := g.2 ⟨z,hz⟩
      change f.1.2 z=f.1.1 (p ⟨z,hz⟩) at hf
      change g.1.2 z=g.1.1 (p ⟨z,hz⟩) at hg
      rw [hf,hg,h1]
    · exact congrFun (congrArg Prod.snd hfg) ⟨z,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hz⟩⟩
  have hb := Fintype.card_le_of_injective Ψ hΨ
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,←pow_add,Fintype.card_coe,Finset.card_sdiff_of_subset
    (Finset.subset_univ _),Finset.card_univ] at hb
  have hS : S.card≤Fintype.card W := Finset.card_le_univ _
  convert hb using 2
  omega

end JSP960.BookPrivateCavity.SameM

