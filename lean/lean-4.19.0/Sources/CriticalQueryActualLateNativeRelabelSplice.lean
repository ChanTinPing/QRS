module

public import CriticalQueryActualLateNativeResidualLaws
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem read_enumeration_equiv_image {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : A≃B) (f : A→V) (E : Finset (V×V)) :
    readEnumerationPairs (f ∘ e.symm) E=(readEnumerationPairs f E).image (Prod.map e e) := by
  classical
  ext z
  obtain ⟨x,y⟩ := z
  unfold readEnumerationPairs
  simp only [mem_filter,mem_univ,true_and,Function.comp_apply,mem_image,Prod.exists,Prod.map_apply,Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨e.symm x,e.symm y,h,e.apply_symm_apply x,e.apply_symm_apply y⟩
  · rintro ⟨a,b,h,rfl,rfl⟩
    simpa only [e.symm_apply_apply] using h

theorem uniformly_relabel_equivalence_transport {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (E : Finset (A×A)) (e : A≃B) :
    mapLaw (uniformlyRelabelPairs E) (fun C=>C.image (Prod.map e e))=
      uniformlyRelabelPairs (E.image (Prod.map e e)) := by
  classical
  let p := uniformFinite (Equiv.Perm A)
  let q := uniformFinite (Equiv.Perm B)
  have hp : mapLaw p e.permCongr=q := by
    apply uniform_map_from_fibre_permutations
    intro a b
    let g : Equiv.Perm (Equiv.Perm A) := Equiv.swap (e.permCongr.symm a) (e.permCongr.symm b)
    refine ⟨g,fun z=>?_⟩
    have h := Equiv.swap_apply_left (e.permCongr.symm a) (e.permCongr.symm b)
    change g (e.permCongr.symm a)=e.permCongr.symm b at h
    calc
      e.permCongr (g z)=b ↔ g z=e.permCongr.symm b := e.permCongr.apply_eq_iff_eq_symm_apply
      _ ↔ z=e.permCongr.symm a := by rw [←h,g.injective.eq_iff]
      _ ↔ e.permCongr z=a := (e.permCongr.apply_eq_iff_eq_symm_apply).symm
  unfold uniformlyRelabelPairs
  change mapLaw (mapLaw p (fun σ=>E.image (Prod.map σ σ))) (fun C=>C.image (Prod.map e e))=
    mapLaw q (fun σ=>(E.image (Prod.map e e)).image (Prod.map σ σ))
  rw [map_comp_law,←hp,map_comp_law]
  congr 1
  funext σ
  simp only [Function.comp_apply,image_image]
  congr 1
  funext z
  rcases z with ⟨x,y⟩
  simp

/-- Pointwise graph assembly under ordered split, after one final
uniform label draw. A separate random relabel inside the residual
can be inserted without changing this graph law. -/
theorem native_spliced_labelled_sample_read
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (L H : List V)
    (d : V) (r : ℕ) (hN : (L++H).Nodup) (hR : (L++H).toFinset=S)
    (hLen : L.length+H.length=r)
    (P : Finset (Fin L.length×Fin L.length)) (Q : Finset (Fin H.length×Fin H.length))
    (hRead : readEnumerationPairs
      (Sum.elim (fun i : Fin L.length=>L.getD i.val d) (fun i : Fin H.length=>H.getD i.val d))
      (literalInducedPairs G S)=concatenateDisjointPairs P Q) :
    let e : Fin L.length ⊕ Fin H.length≃Fin r := finSumFinEquiv.trans (finCongr hLen)
    uniformlyRelabelPairs (nativeOrdinalSamplePairs G r d S)=
      uniformlyRelabelPairs ((concatenateDisjointPairs P Q).image (Prod.map e e)) := by
  classical
  let e : Fin L.length ⊕ Fin H.length≃Fin r := finSumFinEquiv.trans (finCongr hLen)
  have hS : S.toList.length=r := by
    have h := List.toFinset_card_of_nodup hN
    rw [hR,List.length_append,hLen] at h
    rwa [length_toList]
  obtain ⟨u,hu⟩ := enumerated_list_equiv_of_nodup S.toList d (nodup_toList _)
  let u₀ : ↥S.toList.toFinset≃↥S := Equiv.subtypeEquivRight
    (fun x : V=>by rw [toList_toFinset])
  let u₁ : Fin r≃↥S := (finCongr hS.symm).trans (u.trans u₀)
  have he (i : Fin r) : (u₁ i).val=S.toList.getD i.val d := by
    change (u ((finCongr hS.symm) i)).val=_
    rw [hu]
    rfl
  have hP := uniform_after_spliced_roster_labels S L H d hN hR (literalInducedPairs G S) (e.trans u₁)
  have hLeft := uniformly_relabel_equivalence_transport
    (readEnumerationPairs (Sum.elim (fun i : Fin L.length=>L.getD i.val d)
      (fun i : Fin H.length=>H.getD i.val d)) (literalInducedPairs G S)) e
  have hRight := uniformly_relabel_equivalence_transport
    (readEnumerationPairs (Subtype.val ∘ e.trans u₁) (literalInducedPairs G S)) e
  have hEq := congrArg (fun p=>mapLaw p (fun U=>U.image (Prod.map e e))) hP
  dsimp only at hEq
  rw [hLeft,hRight,hRead] at hEq
  change uniformlyRelabelPairs ((concatenateDisjointPairs P Q).image (Prod.map e e))=
    uniformlyRelabelPairs ((readEnumerationPairs (Subtype.val ∘ e.trans u₁) (literalInducedPairs G S)).image
      (Prod.map e e)) at hEq
  rw [←read_enumeration_equiv_image] at hEq
  have ht : (Subtype.val ∘ e.trans u₁) ∘ e.symm=fun i : Fin r=>S.toList.getD i.val d := by
    funext i
    simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using he i
  rw [ht] at hEq
  exact hEq.symm

#print axioms native_spliced_labelled_sample_read
end
end JSP960.CriticalQuery.FixedSample
