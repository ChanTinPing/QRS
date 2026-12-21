module

public import TrueFourCycleActualTwoActiveEnrollment
public import TrueFourCyclePassiveBasin
@[expose] public section

/-! Admitted contacts propagate a closed basin in both directions.
This uses the actual paired marked paths and does not assume
that later chronological birth pivots are ordinary. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

variable {m : ℕ} {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

theorem paired_pivot_invariant_face_side
    (P : Presentation O C g os) (S : Edge→Prop) (target : Offer)
    (side : Prop) {depth : ℕ} {left right : O→V} {t : V}
    {c : C} {path : List O}
    (hFocus : ∀ e∈(P.data c).focus, S e ↔ side)
    (hPath : PairedPivotPath (P.catalog∘P.next) P.kind target depth left right t (P.catalog c) path)
    (hFace : ∀ o∈path, ∀ e∈faceEdges (P.kind o), ∀ f∈faceEdges (P.kind o), S e↔S f) :
    ∀ f∈faceEdges target, S f↔side := by
  induction depth generalizing left right t c path with
  | zero => cases hPath
  | succ k ih =>
    cases path with
    | nil => cases hPath
    | cons o ps =>
      obtain ⟨ho,_,_,_,_,_,hRest⟩ := hPath
      obtain ⟨e,he,hEF⟩ := (P.sound c o ho).2.2
      have all (f : Edge) (hf : f∈faceEdges (P.kind o)) : S f↔side :=
        (hFace o List.mem_cons_self f hf e (mem_faceEdges.mpr hEF)).trans (hFocus e he)
      rcases hRest with ⟨hEq,_⟩|⟨_,_,_,hMore⟩
      · exact hEq ▸ all
      · have hChild (f : Edge) (hf : f∈(P.data (P.next o)).focus) : S f↔side := by
          rw [P.childFocus c o ho] at hf
          exact all f (Finset.mem_sdiff.mp hf).1
        exact ih hChild hMore (fun a ha=>hFace a (List.mem_cons_of_mem _ ha))

theorem isolated_registry_basin_const_on_admitted_face
    (L : BirthLog m) (offers : Finset Offer) {a : Edge}
    (hIso : passiveBasinIsolated L offers a) {T : Offer}
    (hT : T∈offers) (hA : L.asEnrollment.admitted T) {e f : Edge}
    (he : e∈faceEdges T) (hf : f∈faceEdges T) :
    registryAncestor L e a↔registryAncestor L f a :=
  ⟨fun h=>isolated_basin_admitted_face L offers hIso hT hA he h f hf,
    fun h=>isolated_basin_admitted_face L offers hIso hT hA hf h e he⟩

theorem isolated_seed_cannot_supply_either_of_two_distinct_active_pivots
    (P : Presentation O C g os) (L : BirthLog m) (offers : Finset Offer)
    {a b : Edge} (ha : a∈L.seed) (hb : b∈L.seed) (hne : a≠b)
    (hIso : passiveBasinIsolated L offers a) (target : Offer)
    {k₁ k₂ : ℕ} {left₁ right₁ left₂ right₂ : O→V} {t₁ t₂ : V}
    {c₁ c₂ : C} {p₁ p₂ : List O}
    (haF : (P.data c₁).focus={a}) (hbF : (P.data c₂).focus={b})
    (hP₁ : PairedPivotPath (P.catalog∘P.next) P.kind target k₁ left₁ right₁ t₁ (P.catalog c₁) p₁)
    (hP₂ : PairedPivotPath (P.catalog∘P.next) P.kind target k₂ left₂ right₂ t₂ (P.catalog c₂) p₂)
    (hAdm : ∀ o∈p₁++p₂,P.kind o∈offers ∧ L.asEnrollment.admitted (P.kind o)) :
    False := by
  have seedSelf (d : Edge) (hd : d∈L.seed) : registryAncestor L d d :=
    ⟨Finset.mem_union_left _ hd,L.ordinaryWithin (Finset.mem_union_left _ hd),
      Finset.not_mem_empty _,Relation.ReflTransGen.refl⟩
  have faceSide (o : O) (ho : o∈p₁++p₂) (e : Edge) (he : e∈faceEdges (P.kind o))
      (f : Edge) (hf : f∈faceEdges (P.kind o)) :
      registryAncestor L e a↔registryAncestor L f a :=
    isolated_registry_basin_const_on_admitted_face L offers hIso (hAdm o ho).1 (hAdm o ho).2 he hf
  have hA : ∀ e∈(P.data c₁).focus, registryAncestor L e a↔True := by
    intro e he
    rw [haF,Finset.mem_singleton] at he
    subst e
    simp [seedSelf a ha]
  have hB : ∀ e∈(P.data c₂).focus, registryAncestor L e a↔False := by
    intro e he
    rw [hbF,Finset.mem_singleton] at he
    subst e
    exact ⟨fun E=>hne (registryAncestor_unique L E (seedSelf b hb)),False.elim⟩
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (by rw [faceEdges_card]; decide : 0<(faceEdges target).card)
  have hIn := paired_pivot_invariant_face_side P (fun e=>registryAncestor L e a) target True
    hA hP₁ (fun o ho=>faceSide o (List.mem_append_left _ ho)) f hf
  have hOut := paired_pivot_invariant_face_side P (fun e=>registryAncestor L e a) target False
    hB hP₂ (fun o ho=>faceSide o (List.mem_append_right _ ho)) f hf
  exact hOut.mp (hIn.mpr trivial)

end
end JSP960.TrueFourCycle

