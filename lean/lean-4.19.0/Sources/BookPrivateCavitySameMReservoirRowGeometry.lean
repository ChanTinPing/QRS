module

public import BookPrivateCavitySameMReservoirFourierInput
public import Mathlib.Data.Sym.Card
public import BookPrivateCavitySameMReservoirCountDeleteMany
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def rowForbidden (row : Finset V) : Finset (Sym2 V) := row.offDiag.image Sym2.mk.uncurry

def pinnedRowForbidden (I J : Finset V) : Finset (Sym2 V) := rowForbidden I∪rowForbidden J

omit [Fintype V] in
theorem rowForbidden_mk (I : Finset V) (x y : V) :
    Sym2.mk.uncurry (x,y)∈rowForbidden I ↔ x∈I ∧ y∈I ∧ x≠y := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
    have ⟨h1,h2,h3⟩ : p.1∈I ∧ p.2∈I ∧ p.1≠p.2 := by
      simpa only [Finset.mem_offDiag] using hp
    rcases Sym2.mk_eq_mk_iff.mp he with he|he
    · rw [he] at h1 h2 h3
      exact ⟨h1,h2,h3⟩
    · rw [he] at h1 h2 h3
      exact ⟨h2,h1,h3.symm⟩
  · rintro ⟨h1,h2,h3⟩
    exact Finset.mem_image.mpr ⟨(x,y),by simp [h1,h2,h3],rfl⟩

omit [Fintype V] in
theorem rowForbidden_card_cap (I : Finset V) :
    (rowForbidden I).card≤I.card^2 := by
  have hsub : I.offDiag ⊆ I×ˢI := fun xy hp => by
    obtain ⟨h1,h2,_⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_product.mpr ⟨h1,h2⟩
  exact Finset.card_image_le.trans ((Finset.card_le_card hsub).trans_eq (by simp [pow_two]))

theorem rowForbidden_cross_cap (I T : Finset V) :
    (crossingSet (rowForbidden I) physicalU physicalV T).card≤
      (min T.card (Fintype.card V-T.card))*I.card := by
  have hsub (T : Finset V) :
      crossingSet (rowForbidden I) physicalU physicalV T ⊆
        ((I∩T) ×ˢ (I∩Tᶜ)).image Sym2.mk.uncurry := by
    intro e h
    obtain ⟨hI,hS⟩ := Finset.mem_filter.mp h
    have hr : Sym2.mk.uncurry (physicalU e,physicalV e)=e := physicalEndpoints_spec e
    rw [←hr] at hI
    obtain ⟨h1,h2,_⟩ := (rowForbidden_mk I _ _).mp hI
    rcases hS with ⟨hu,hv⟩|⟨hv,hu⟩
    · exact Finset.mem_image.mpr ⟨(physicalU e,physicalV e),
        Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨h1,hu⟩,
          Finset.mem_inter.mpr ⟨h2,Finset.mem_compl.mpr hv⟩⟩,hr⟩
    · exact Finset.mem_image.mpr ⟨(physicalV e,physicalU e),
        Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨h2,hv⟩,
          Finset.mem_inter.mpr ⟨h1,Finset.mem_compl.mpr hu⟩⟩,Sym2.eq_swap.trans hr⟩
  have h₁ (T : Finset V) : (crossingSet (rowForbidden I) physicalU physicalV T).card≤T.card*I.card := by
    refine ((Finset.card_le_card (hsub T)).trans Finset.card_image_le).trans ?_
    rw [Finset.card_product]
    apply Nat.mul_le_mul
    · exact Finset.card_le_card Finset.inter_subset_right
    · exact Finset.card_le_card Finset.inter_subset_left
  have h₂ := h₁ Tᶜ
  rw [physical_crossing_compl,Finset.card_compl] at h₂
  by_cases h : T.card≤Fintype.card V-T.card
  · rw [min_eq_left h]
    exact h₁ T
  · rw [min_eq_right (le_of_not_ge h)]
    exact h₂

omit [Fintype V] in
theorem pinnedForbidden_cross_union (I J : Finset V) (u v : Sym2 V→V) (T : Finset V) :
    crossingSet (pinnedRowForbidden I J) u v T =
      crossingSet (rowForbidden I) u v T∪crossingSet (rowForbidden J) u v T := by
  rw [pinnedRowForbidden,crossingSet,crossingSet,crossingSet,Finset.filter_union]

theorem pinnedForbidden_cross_cap (I J T : Finset V) :
    (crossingSet (pinnedRowForbidden I J) physicalU physicalV T).card≤
      (min T.card (Fintype.card V-T.card))*(I.card+J.card) := by
  rw [pinnedForbidden_cross_union]
  exact (Finset.card_union_le _ _).trans
    ((Nat.add_le_add (rowForbidden_cross_cap I T) (rowForbidden_cross_cap J T)).trans_eq (Nat.mul_add _ _ _).symm)

omit [Fintype V] in
theorem pinnedForbidden_total_cap (I J : Finset V) :
    (pinnedRowForbidden I J).card≤I.card^2+J.card^2 :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add (rowForbidden_card_cap I) (rowForbidden_card_cap J))

def rowReservoir (L : Finset (Sym2 V)) (I J : Finset V) : Finset (Sym2 V) :=
  L\pinnedRowForbidden I J

omit [Fintype V] in
theorem rowReservoir_subset (L : Finset (Sym2 V)) (I J : Finset V) :
    rowReservoir L I J⊆L := Finset.sdiff_subset

theorem rowReservoir_cross_budget (L : Finset (Sym2 V)) (I J T : Finset V) :
    (crossingSet L physicalU physicalV T).card≤
      (crossingSet (rowReservoir L I J) physicalU physicalV T).card+
        (min T.card (Fintype.card V-T.card))*(I.card+J.card) := by
  have he : crossingSet L physicalU physicalV T ⊆
      crossingSet (rowReservoir L I J) physicalU physicalV T ∪
      crossingSet (pinnedRowForbidden I J) physicalU physicalV T := by
    intro e he
    obtain ⟨hL,hcut⟩ := Finset.mem_filter.mp he
    by_cases hP : e∈pinnedRowForbidden I J
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP,hcut⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hL,hP⟩,hcut⟩)
  exact (Finset.card_le_card he).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (pinnedForbidden_cross_cap I J T) _))

omit [Fintype V] in
theorem rowReservoir_total_budget (L : Finset (Sym2 V)) (I J : Finset V) :
    L.card≤(rowReservoir L I J).card+I.card^2+J.card^2 := by
  have hh : L⊆rowReservoir L I J∪pinnedRowForbidden I J := by
    intro e he
    by_cases hb : e∈pinnedRowForbidden I J
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,hb⟩)
  have h := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
  linarith only [h,pinnedForbidden_total_cap I J]

omit [Fintype V] in
theorem rowForbidden_new_singleton (I I' : Finset V) (z : V) (hI : I'⊆insert z I) :
    rowForbidden I'\rowForbidden I ⊆ I.image (fun y => Sym2.mk.uncurry (z,y)) := by
  intro e h
  refine Sym2.inductionOn e (fun x y h => ?_) h
  obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hx,hy,hne⟩ := (rowForbidden_mk I' x y).mp hp
  rcases Finset.mem_insert.mp (hI hx) with hxz|hxI <;> rcases Finset.mem_insert.mp (hI hy) with hyz|hyI
  · exact (hne (hxz.trans hyz.symm)).elim
  · exact Finset.mem_image.mpr ⟨y,hyI,by rw [hxz]; rfl⟩
  · exact Finset.mem_image.mpr ⟨x,hxI,by rw [hyz]; exact Sym2.eq_swap⟩
  · exact (hn ((rowForbidden_mk I x y).mpr ⟨hxI,hyI,hne⟩)).elim

omit [Fintype V] in
theorem rowReservoir_new_blocked (L : Finset (Sym2 V)) (I J I' J' : Finset V)
    (u v : V) (hu : I'⊆insert u I) (hv : J'⊆insert v J) :
    (rowReservoir L I J\rowReservoir L I' J').card≤I.card+J.card := by
  have hsub : rowReservoir L I J\rowReservoir L I' J' ⊆
       (I.image fun y => Sym2.mk.uncurry (u,y)) ∪ (J.image fun y => Sym2.mk.uncurry (v,y)) := by
    intro e he
    have ⟨hO,hN⟩ := Finset.mem_sdiff.mp he
    have ⟨hL,hb⟩ := Finset.mem_sdiff.mp hO
    have hB : e∈pinnedRowForbidden I' J' := by
      by_contra h
      exact hN (Finset.mem_sdiff.mpr ⟨hL,h⟩)
    rcases Finset.mem_union.mp hB with hI|hJ
    · exact Finset.mem_union_left _ (rowForbidden_new_singleton I I' u hu
        (Finset.mem_sdiff.mpr ⟨hI,fun hh => hb (Finset.mem_union_left _ hh)⟩))
    · exact Finset.mem_union_right _ (rowForbidden_new_singleton J J' v hv
        (Finset.mem_sdiff.mpr ⟨hJ,fun hh => hb (Finset.mem_union_right _ hh)⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

omit [Fintype V] in
theorem rowReservoir_new_constraint_within_intersection {A : Type*} (T : Finset A)
    (C : A→Finset (Sym2 V)) (L : Finset (Sym2 V)) (I J I' J' : Finset V)
    (S : Finset (Sym2 V)) (hS : S⊆(rowReservoir L I J)∩(rowReservoir L I' J')) :
    Compatible (restrictConstraints T C (rowReservoir L I J)) C S ↔
      Compatible (restrictConstraints T C (rowReservoir L I' J')) C S := by
  constructor
  · intro h k hk hsub
    have hT := (Finset.mem_filter.mp hk).1
    exact h k (Finset.mem_filter.mpr ⟨hT,fun e he => Finset.mem_inter.mp (hS (hsub he)) |>.1⟩) hsub
  · intro h k hk hsub
    have hT := (Finset.mem_filter.mp hk).1
    exact h k (Finset.mem_filter.mpr ⟨hT,fun e he => Finset.mem_inter.mp (hS (hsub he)) |>.2⟩) hsub

end JSP960.BookPrivateCavity.SameM.Reservoir

