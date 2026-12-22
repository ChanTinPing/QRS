module

public import CriticalQueryTrueResidualForestLiftConnected
public import CriticalQueryTrueResidualForestPairCodimTwo
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem forest_lift_flat_top_exact_if (F : Finset E→Prop) (m : ℕ) (hm : Fintype.card E≤m)
    (q : FiniteLaw (FeasibleEdgeState E F)) (T : Finset (E⊕Fin m)) (hT : T.card=m) :
    (forestLiftTopFlat F m (forestPolarizedLift F m hm q)).mass T=
      if hF : F T.toLeft then q.mass ⟨T.toLeft,hF⟩/(m.choose T.toLeft.card:ℝ) else 0 := by
  classical
  by_cases hF : F T.toLeft
  · let x : ForestLiftTop F m := ⟨(⟨T.toLeft,hF⟩,T.toRight),(card_toLeft_add_card_toRight (u:=T)).trans hT⟩
    have hx : forestLiftTopLabels x=T := toLeft_disjSum_toRight
    rw [←hx,forest_lift_top_flat_mass_exact]
    simp only [forestLiftTopLabels,toLeft_disjSum,dite_eq_left x.val.1.property,forest_polarized_lift_mass_exact]
  · rw [dite_eq_right hF]
    change (∑ x : ForestLiftTop F m,if forestLiftTopLabels x=T then
      (forestPolarizedLift F m hm q).mass x else 0)=0
    apply sum_eq_zero
    intro x _
    apply ite_eq_right
    intro he
    have h := congrArg Finset.toLeft he
    simp only [forestLiftTopLabels,toLeft_disjSum] at h
    exact hF (h ▸ x.val.1.property)

abbrev ForestFreeRealSite (F : Finset E→Prop) (m : ℕ) (S : Finset (E⊕Fin m)) :=
  {x : E // Sum.inl x∉S ∧ F (insert x S.toLeft)}

abbrev ForestFreeDummy (m : ℕ) (S : Finset (E⊕Fin m)) :=
  {d : Fin m // Sum.inr d∉S}

omit [Fintype E] in
theorem forest_free_dummy_card (m : ℕ) (S : Finset (E⊕Fin m)) :
    Fintype.card (ForestFreeDummy m S)=m-S.toRight.card := by
  have he : (univ : Finset (Fin m)).filter (fun d=>Sum.inr d∉S)=univ\S.toRight := by
    ext d; simp
  have h := Fintype.card_subtype (p:=fun d : Fin m=>Sum.inr d∉S)
  rw [h,he,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

def forest_lift_split_real_dummy (F : Finset E→Prop) (m : ℕ)
    (hDC : ∀ x y : Finset E,y⊆x → F x → F y) (hm : Fintype.card E≤m)
    (q : FiniteLaw (FeasibleEdgeState E F)) (hq : ∀ x,0<q.mass x)
    (S : Finset (E⊕Fin m)) (hS : S.card+1≤m) (hF : F S.toLeft) :
    ForestFreeRealSite F m S⊕ForestFreeDummy m S ≃
      UniformFaceSites (forestLiftTopFlat F m (forestPolarizedLift F m hm q)) S := by
  classical
  let Q := forestLiftTopFlat F m (forestPolarizedLift F m hm q)
  have hFst (x : E) : Sum.inl x∈uniformFaceLinkSupport Q S ↔ Sum.inl x∉S ∧ F (insert x S.toLeft) := by
    rw [uniform_face_link_support_mem,forest_lift_supported_face_iff F m hDC hm q hq]
    have hM : (insert (.inl x) S).card≤m := (card_insert_le ..).trans hS
    simp [hM]
  have hSnd (d : Fin m) : Sum.inr d∈uniformFaceLinkSupport Q S ↔ Sum.inr d∉S := by
    rw [uniform_face_link_support_mem,forest_lift_supported_face_iff F m hDC hm q hq]
    have hM : (insert (.inr d) S).card≤m := (card_insert_le ..).trans hS
    simp [hM,hF]
  exact
    { toFun := fun x=>match x with
        | .inl a=>⟨.inl a.val,(hFst a.val).mpr a.property⟩
        | .inr b=>⟨.inr b.val,(hSnd b.val).mpr b.property⟩
      invFun := fun x=>match h : x.val with
        | .inl a=>.inl ⟨a,(hFst a).mp (h ▸ x.property)⟩
        | .inr b=>.inr ⟨b,(hSnd b).mp (h ▸ x.property)⟩
      left_inv := by
        rintro (a|b)
        · cases a; rfl
        · cases b; rfl
      right_inv := by rintro ⟨a,h⟩; cases a <;> rfl }
end
end JSP960.CriticalQuery.Predictable
