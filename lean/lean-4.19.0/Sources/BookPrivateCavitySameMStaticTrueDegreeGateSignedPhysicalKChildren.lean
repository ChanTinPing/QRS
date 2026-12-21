module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTypedParentPair
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_k_children (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (e : CutEdge g) (q : CutFace T)
    (hq : q∈(physicalCatalog g T hw).offers e) (τ : CutFace T) :
    let C := physicalCatalog g T hw
    (if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0)=
      (degreeGateIncWeight τ.1 (C.left e q).1+degreeGateIncWeight τ.1 (C.right e q).1)-(if τ=q then 2 else 0) := by
  intro C
  have h := degree_gate_physical_triangle_labelled g T hw e q hq
  change q.1.edges.toFinset={e.1,(C.left e q).1,(C.right e q).1} ∧ _ at h
  have heL : e.1≠(C.left e q).1 := fun hx=>h.2.1 (Subtype.ext hx)
  have heR : e.1≠(C.right e q).1 := fun hx=>h.2.2.1 (Subtype.ext hx)
  have hLR : (C.left e q).1≠(C.right e q).1 := fun hx=>h.2.2.2 (Subtype.ext hx)
  have hl : (C.left e q).1∈q.1.edges := List.mem_toFinset.mp (by rw [h.1]; simp)
  have hr : (C.right e q).1∈q.1.edges := List.mem_toFinset.mp (by rw [h.1]; simp)
  by_cases hT : τ=q
  · subst τ
    norm_num [degreeGateAttenuated,degreeGateIncWeight,hl,hr]
  · have hT' : q.1≠τ.1 := fun heq=>hT (Subtype.ext heq.symm)
    have hAff : degreeGateAttenuated e.1 q.1 τ.1 ↔
        (C.left e q).1∈τ.1.edges ∨ (C.right e q).1∈τ.1.edges := by
      constructor
      · rintro ⟨_,x,hx,hxe,hxτ⟩
        have hKids := List.mem_toFinset.mpr hx
        rw [h.1] at hKids
        rcases (show x=(C.left e q).1 ∨ x=(C.right e q).1 by simpa [hxe] using hKids) with hxl|hxr
        · exact Or.inl (hxl ▸ hxτ)
        · exact Or.inr (hxr ▸ hxτ)
      · rintro (hL|hR)
        · exact ⟨hT',_,hl,Ne.symm heL,hL⟩
        · exact ⟨hT',_,hr,Ne.symm heR,hR⟩
    by_cases hl' : (C.left e q).1∈τ.1.edges <;> by_cases hr' : (C.right e q).1∈τ.1.edges
    · exact False.elim (hLR (degree_gate_affected_unique_child q.1 τ.1 hT' _ _ hl hr hl' hr'))
    · simp [hAff,degreeGateIncWeight,hT,hl',hr']
    · simp [hAff,degreeGateIncWeight,hT,hl',hr']
    · simp [hAff,degreeGateIncWeight,hT,hl',hr']

theorem degree_gate_physical_signed_weight_count (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (i : CutEdge g) :
    (∑ τ : CutFace T,|degreeGateIncWeight τ.1 i.1|)=((physicalCatalog g T hw).offers i).card := by
  classical
  rw [univ_eq_attach,sum_attach T (fun τ=>|degreeGateIncWeight τ i.1|),
    degree_gate_physical_offer_support_card]
  unfold degreeGateIncWeight degreeGateIncDegree
  simp only [apply_ite abs,abs_one,abs_zero,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

end
end JSP960.BookPrivateCavity
