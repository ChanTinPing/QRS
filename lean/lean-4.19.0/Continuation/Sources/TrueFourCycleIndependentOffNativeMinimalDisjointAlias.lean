module

public import TrueFourCycleIndependentOffNativeMultipleRepeatDisjointShortEmpty
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Saturation means no alias can involve an endpoint outside the
four prescribed exposing positions, independent of arm order. -/
theorem off_native_deficit_saturated_on_endpoints
    {X Y : Type*} [DecidableEq X] [DecidableEq Y] (paint : X→Y)
    (A U : Finset X) (hAU : A⊆U)
    (hLoss : U.card-(U.image paint).card=A.card-(A.image paint).card) :
    Set.InjOn paint ↑(U\A) ∧ Disjoint (A.image paint) ((U\A).image paint) := by
  classical
  have hSplit : A∪(U\A)=U := by
    ext x
    simp only [mem_union,mem_sdiff]
    constructor
    · exact fun h=>h.elim (fun h=>hAU h) And.left
    · intro hx
      by_cases ha : x∈A
      · exact Or.inl ha
      · exact Or.inr ⟨hx,ha⟩
  have hDis : Disjoint A (U\A) := by
    rw [Finset.disjoint_left]
    exact fun x hx hy=>(mem_sdiff.mp hy).2 hx
  have hCard : A.card+(U\A).card=U.card := by
    rw [←Finset.card_union_of_disjoint hDis,hSplit]
  have hImg : (A.image paint∪(U\A).image paint).card=(U.image paint).card := by
    rw [←Finset.image_union,hSplit]
  have hUnion := Finset.card_union_add_card_inter (A.image paint) ((U\A).image paint)
  rw [hImg] at hUnion
  have h₁ : (A.image paint).card≤A.card := card_image_le
  have h₂ : ((U\A).image paint).card≤(U\A).card := card_image_le
  have h₃ : (U.image paint).card≤U.card := card_image_le
  have hC : ((U\A).image paint).card=(U\A).card := by omega
  have hZero : (A.image paint∩(U\A).image paint).card=0 := by omega
  refine ⟨Finset.card_image_iff.mp hC,?_⟩
  rw [Finset.disjoint_left]
  intro y hy hz
  have hMem := mem_inter.mpr ⟨hy,hz⟩
  rw [Finset.card_eq_zero.mp hZero] at hMem
  exact not_mem_empty _ hMem

theorem off_native_minimal_disjoint_alias_is_cross_endpoint
    {X Y : Type*} [DecidableEq X] [DecidableEq Y] (paint : X→Y)
    (E F U : Finset X) (hSub : E∪F⊆U)
    (hE : Set.InjOn paint ↑E) (hF : Set.InjOn paint ↑F)
    (hLoss : U.card-(U.image paint).card=(E∪F).card-((E∪F).image paint).card)
    (x z : X) (hx : x∈U) (hz : z∈U) (hNe : x≠z) (hEq : paint x=paint z) :
    (x∈E ∧ z∈F) ∨ (x∈F ∧ z∈E) := by
  classical
  obtain ⟨hInj,hSep⟩ := off_native_deficit_saturated_on_endpoints paint (E∪F) U hSub hLoss
  have hAcross (a b : X) (ha : a∈E∪F) (hb : b∈U\(E∪F)) (hab : paint a=paint b) : False :=
    Finset.disjoint_left.mp hSep (mem_image_of_mem _ ha)
      (hab.symm ▸ mem_image_of_mem _ hb)
  have hBoth : x∈E∪F ∧ z∈E∪F := by
    by_cases hA : x∈E∪F <;> by_cases hB : z∈E∪F
    · exact ⟨hA,hB⟩
    · exact False.elim (hAcross x z hA (mem_sdiff.mpr ⟨hz,hB⟩) hEq)
    · exact False.elim (hAcross z x hB (mem_sdiff.mpr ⟨hx,hA⟩) hEq.symm)
    · exact False.elim (hNe (hInj (mem_sdiff.mpr ⟨hx,hA⟩) (mem_sdiff.mpr ⟨hz,hB⟩) hEq))
  rcases mem_union.mp hBoth.1 with hxE|hxF <;> rcases mem_union.mp hBoth.2 with hzE|hzF
  · exact False.elim (hNe (hE hxE hzE hEq))
  · exact Or.inl ⟨hxE,hzF⟩
  · exact Or.inr ⟨hxF,hzE⟩
  · exact False.elim (hNe (hF hxF hzF hEq))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
