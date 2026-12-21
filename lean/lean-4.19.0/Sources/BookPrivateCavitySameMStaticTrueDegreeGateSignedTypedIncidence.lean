module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalRowK
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedZeroParentRows
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedNormalizedColumn
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_offer_support_map (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (e : CutEdge g) :
    let C := physicalCatalog g T hw
    (C.offers e).map (⟨Subtype.val,Subtype.val_injective⟩ : CutFace T ↪ Offer) =
      T.filter (fun t=>e.1∈t.edges) := by
  intro C
  ext t
  constructor
  · intro ht
    obtain ⟨q,hq,rfl⟩ := mem_map.mp ht
    exact mem_filter.mpr ⟨q.2,mem_faceEdges.mp ((mem_physicalCatalog g T hw q e).mp hq)⟩
  · intro ht
    let q : CutFace T := ⟨t,(mem_filter.mp ht).1⟩
    exact mem_map.mpr ⟨q,(mem_physicalCatalog g T hw q e).mpr (mem_faceEdges.mpr (mem_filter.mp ht).2),rfl⟩

theorem degree_gate_physical_offer_support_sum (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (e : CutEdge g) (F : Offer→ℝ) :
    let C := physicalCatalog g T hw
    (∑ q∈C.offers e,F q.1) = ∑ t∈T.filter (fun t=>e.1∈t.edges), F t := by
  intro C
  rw [←degree_gate_physical_offer_support_map g T hw e,Finset.sum_map]
  rfl

theorem degree_gate_physical_offer_support_card (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (e : CutEdge g) :
    (((physicalCatalog g T hw).offers e).card:ℝ)=degreeGateIncDegree T e.1 := by
  rw [←Finset.card_map (f:=(⟨Subtype.val,Subtype.val_injective⟩ : CutFace T ↪ Offer)),
    degree_gate_physical_offer_support_map]
  rfl

theorem degree_gate_physical_triangle_labelled (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (e : CutEdge g) (q : CutFace T)
    (hq : q∈(physicalCatalog g T hw).offers e) :
    let C := physicalCatalog g T hw
    q.1.edges.toFinset={e.1,(C.left e q).1,(C.right e q).1} ∧
      e≠C.left e q ∧ e≠C.right e q ∧ C.left e q≠C.right e q := by
  intro C
  have he : e∈physicalFace g T hw q :=
    (mem_physicalFace g T hw q e).mpr ((mem_physicalCatalog g T hw q e).mp hq)
  have hCh := cutCatalog_children T.attach (physicalFace g T hw) (physicalFace_card g T hw) e q he
  change (physicalFace g T hw q).erase e={C.left e q,C.right e q} ∧ C.left e q≠C.right e q at hCh
  have hl : C.left e q∈(physicalFace g T hw q).erase e := by rw [hCh.1]; simp
  have hr : C.right e q∈(physicalFace g T hw q).erase e := by rw [hCh.1]; simp
  refine ⟨?_,(mem_erase.mp hl).1.symm,(mem_erase.mp hr).1.symm,hCh.2⟩
  ext f
  constructor
  · intro hf
    have hfG : f∈g.toFinset := List.mem_toFinset.mpr (eligible_iff_edges.mp (hw q.1 q.2) f (List.mem_toFinset.mp hf))
    let e' : CutEdge g := ⟨f,hfG⟩
    have hf' : e'∈physicalFace g T hw q := (mem_physicalFace g T hw q e').mpr (mem_faceEdges.mpr (List.mem_toFinset.mp hf))
    by_cases eq : e'=e
    · exact mem_insert.mpr (Or.inl (congrArg Subtype.val eq))
    · have h : e'∈(physicalFace g T hw q).erase e := mem_erase.mpr ⟨eq,hf'⟩
      rw [hCh.1] at h
      simp only [mem_insert,mem_singleton] at h ⊢
      exact Or.inr (h.imp (congrArg Subtype.val) (congrArg Subtype.val))
  · intro hf
    simp only [mem_insert,mem_singleton] at hf
    rcases hf with he'|hl'|hr'
    · exact he'.symm ▸ List.mem_toFinset.mpr (mem_faceEdges.mp ((mem_physicalFace g T hw q e).mp he))
    · exact hl'.symm ▸ List.mem_toFinset.mpr (mem_faceEdges.mp ((mem_physicalFace g T hw q _).mp (mem_erase.mp hl).2))
    · exact hr'.symm ▸ List.mem_toFinset.mpr (mem_faceEdges.mp ((mem_physicalFace g T hw q _).mp (mem_erase.mp hr).2))

theorem degree_gate_physical_parent_row_sum (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (e : CutEdge g) (τ : CutFace T) :
    let C := physicalCatalog g T hw
    let k : CutEdge g→CutFace T→ℝ := fun i q=>if degreeGateAttenuated i.1 q.1 τ.1 then 1 else 0
    (∑ q∈C.offers e,(k e q+k (C.left e q) q+k (C.right e q) q))=
      2*(((C.offers e).card-1:ℝ)*degreeGateIncWeight τ.1 e.1+(∑ q∈C.offers e,k e q)) := by
  intro C k
  have hEq (q : CutFace T) (hq : q∈C.offers e) :
      k e q+k (C.left e q) q+k (C.right e q) q=
        (∑ b∈q.1.edges.toFinset,if degreeGateAttenuated b q.1 τ.1 then (1:ℝ) else 0) := by
    have h := degree_gate_physical_triangle_labelled g T hw e q hq
    dsimp only at h
    change q.1.edges.toFinset={e.1,(C.left e q).1,(C.right e q).1} ∧ _ at h
    rw [h.1]
    have heL : e.1≠(C.left e q).1 := fun hx=>h.2.1 (Subtype.ext hx)
    have heR : e.1≠(C.right e q).1 := fun hx=>h.2.2.1 (Subtype.ext hx)
    have hLR : (C.left e q).1≠(C.right e q).1 := fun hx=>h.2.2.2 (Subtype.ext hx)
    rw [sum_insert (by simp [heL,heR]),sum_insert (by simp [hLR]),sum_singleton]
    dsimp [k]; ring
  calc
    _ = ∑ q∈C.offers e,∑ b∈q.1.edges.toFinset,if degreeGateAttenuated b q.1 τ.1 then (1:ℝ) else 0 :=
      sum_congr rfl hEq
    _ = _ := by
      let A := fun t : Offer=>∑ b∈t.edges.toFinset, if degreeGateAttenuated b t τ.1 then (1:ℝ) else 0
      let F := fun t : Offer=>if degreeGateAttenuated e.1 t τ.1 then (1:ℝ) else 0
      have ha := degree_gate_physical_offer_support_sum g T hw e A
      have hf := degree_gate_physical_offer_support_sum g T hw e F
      change (∑ q∈C.offers e,A q.1) = 2*(((C.offers e).card-1:ℝ)*degreeGateIncWeight τ.1 e.1+
        (∑ q∈C.offers e,F q.1))
      rw [ha,hf]
      have h := degree_gate_parent_row_sum T τ.1 τ.2 e.1
      dsimp only at h
      rw [degree_gate_physical_offer_support_card g T hw e]
      exact h

end
end JSP960.BookPrivateCavity
