module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterActualFlow
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedParentPair
public import BookPrivateCavitySameMStaticTrueDegreeGateNativeForce
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset Set JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_weight_is_affine (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T) (e : CutEdge g) (q : CutFace T)
    (hq : q∈(physicalCatalog g T hw).offers e) :
    let C := physicalCatalog g T hw
    C.degreeGateParameterWeight τ e q=
      DegreeGateParameterJet.affine 1 (-if degreeGateAttenuated e.1 q.1 τ.1 then 1 else 0) := by
  intro C
  have he : e∈physicalFace g T hw q := (mem_physicalFace g T hw q e).mpr ((mem_physicalCatalog g T hw q e).mp hq)
  have hCh := cutCatalog_children T.attach (physicalFace g T hw) (physicalFace_card g T hw) e q he
  change (physicalFace g T hw q).erase e={C.left e q,C.right e q} ∧ C.left e q≠C.right e q at hCh
  have hL : C.left e q∈(physicalFace g T hw q).erase e := by rw [hCh.1]; simp
  have hR : C.right e q∈(physicalFace g T hw q).erase e := by rw [hCh.1]; simp
  have hE (r : CutEdge g) :
      τ∈C.privateOffers r (some q) ↔ τ≠q ∧ r.1∈τ.1.edges := by
    change τ∈(C.offers r).erase q ↔ _
    rw [mem_erase,mem_physicalCatalog]
    simp [mem_faceEdges]
  have hDistinct : ¬(τ∈C.privateOffers (C.left e q) (some q) ∧ τ∈C.privateOffers (C.right e q) (some q)) := by
    rintro ⟨h₁,h₂⟩
    have h₁' := (hE _).mp h₁
    have h₂' := (hE _).mp h₂
    apply hCh.2
    apply Subtype.ext
    exact degree_gate_affected_unique_child q.1 τ.1 (fun h=>h₁'.1 (Subtype.ext h.symm))
      _ _ (mem_faceEdges.mp ((mem_physicalFace g T hw q _).mp (mem_of_mem_erase hL)))
      (mem_faceEdges.mp ((mem_physicalFace g T hw q _).mp (mem_of_mem_erase hR))) h₁'.2 h₂'.2
  have hiff : degreeGateAttenuated e.1 q.1 τ.1 ↔
      τ∈C.privateOffers (C.left e q) (some q) ∨ τ∈C.privateOffers (C.right e q) (some q) := by
    constructor
    · rintro ⟨hNe,x,hx,hxe,hxτ⟩
      have hxg : x∈g.toFinset := List.mem_toFinset.mpr (eligible_iff_edges.mp (hw q.1 q.2) x hx)
      let r : CutEdge g := ⟨x,hxg⟩
      have hrP : r∈physicalFace g T hw q :=
        (mem_physicalFace g T hw q r).mpr (mem_faceEdges.mpr hx)
      have hr : r∈(physicalFace g T hw q).erase e :=
        mem_erase.mpr ⟨fun h=>hxe (congrArg Subtype.val h),hrP⟩
      rw [hCh.1] at hr
      have hp : τ∈C.privateOffers r (some q) :=
        (hE r).mpr ⟨fun h=>hNe (congrArg Subtype.val h).symm,hxτ⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with hl|hr
      · exact Or.inl (hl ▸ hp)
      · exact Or.inr (hr ▸ hp)
    · have hAux (r : CutEdge g) (hr : r∈(physicalFace g T hw q).erase e)
          (hp : τ∈C.privateOffers r (some q)) : degreeGateAttenuated e.1 q.1 τ.1 := by
        obtain ⟨hn,hp'⟩ := (hE r).mp hp
        exact ⟨fun h=>hn (Subtype.ext h.symm),r.1,
          mem_faceEdges.mp ((mem_physicalFace g T hw q r).mp (mem_of_mem_erase hr)),
          fun h=>(mem_erase.mp hr).1 (Subtype.ext h),hp'⟩
      rintro (h|h)
      · exact hAux _ hL h
      · exact hAux _ hR h
  unfold Catalog.degreeGateParameterWeight
  dsimp only
  rw [hiff]
  by_cases h₁ : τ∈C.privateOffers (C.left e q) (some q) <;>
    by_cases h₂ : τ∈C.privateOffers (C.right e q) (some q)
  · exact False.elim (hDistinct ⟨h₁,h₂⟩)
  all_goals
    simp [h₁,h₂,DegreeGateParameterJet.affine,DegreeGateParameterJet.mul]

end
end JSP960.BookPrivateCavity
