module

public import TrueFourCycleIndependentOffNativeMinimalDisjointAlias
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- In one real triangle two unequal live edges cover exactly three
labels. Equal live edges cover exactly two. The four formal endpoint
slots therefore already exhaust the minimum possible aliases. -/
theorem off_native_minimal_endpoint_loss_exact
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (paint : X→Y) (E F : Finset X) (T : Finset Y)
    (hE : E.card=2) (hF : F.card=2) (hDis : Disjoint E F)
    (hEP : Set.InjOn paint ↑E) (hFP : Set.InjOn paint ↑F)
    (hType : T.card=3) (hOn : (E∪F).image paint⊆T) :
    (E∪F).card-((E∪F).image paint).card =
      if E.image paint=F.image paint then 2 else 1 := by
  classical
  have hFour : (E∪F).card=4 := by rw [Finset.card_union_of_disjoint hDis,hE,hF]
  have hEp : (E.image paint).card=2 := (Finset.card_image_of_injOn hEP).trans hE
  have hFp : (F.image paint).card=2 := (Finset.card_image_of_injOn hFP).trans hF
  by_cases he : E.image paint=F.image paint
  · rw [ite_eq_left he,hFour,Finset.image_union,he,Finset.union_self,hFp]
  · rw [ite_eq_right he,hFour,Finset.image_union]
    have hUpper : (E.image paint∪F.image paint).card≤3 := by
      rw [←Finset.image_union,←hType]
      exact Finset.card_le_card hOn
    have hLower : 3≤(E.image paint∪F.image paint).card := by
      by_contra! hLt
      have hcE : (E.image paint∪F.image paint).card≤(E.image paint).card := by omega
      have hcF : (E.image paint∪F.image paint).card≤(F.image paint).card := by omega
      have ha := Finset.eq_of_subset_of_card_le (show E.image paint⊆E.image paint∪F.image paint from subset_union_left) hcE
      have hb := Finset.eq_of_subset_of_card_le (show F.image paint⊆E.image paint∪F.image paint from subset_union_right) hcF
      exact he (ha.trans hb.symm)
    omega

theorem off_native_all_minimal_disjoint_early_aliases_are_cross
    {X Y : Type*} [DecidableEq X] [DecidableEq Y] (paint : X→Y)
    (E F U : Finset X) (T : Finset Y) (hSub : E∪F⊆U)
    (hE : E.card=2) (hF : F.card=2) (hDis : Disjoint E F)
    (hEP : Set.InjOn paint ↑E) (hFP : Set.InjOn paint ↑F)
    (hType : T.card=3) (hOn : (E∪F).image paint⊆T)
    (hMinimal : U.card-(U.image paint).card =
      if E.image paint=F.image paint then 2 else 1)
    (x z : X) (hx : x∈U) (hz : z∈U) (hNe : x≠z) (hEq : paint x=paint z) :
    (x∈E ∧ z∈F) ∨ (x∈F ∧ z∈E) :=
  off_native_minimal_disjoint_alias_is_cross_endpoint paint E F U hSub hEP hFP
    (hMinimal.trans (off_native_minimal_endpoint_loss_exact paint E F T hE hF hDis hEP hFP hType hOn).symm)
    x z hx hz hNe hEq

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
