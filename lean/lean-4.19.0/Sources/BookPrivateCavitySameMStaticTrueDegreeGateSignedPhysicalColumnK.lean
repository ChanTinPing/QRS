module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalRowK
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset Set JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_signed_gate_column (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (e : CutEdge g) (q : CutFace T)
    (hq : q∈(physicalCatalog g T hw).offers e) :
    let C := physicalCatalog g T hw
    (∑ τ : CutFace T,(if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0))≤
      ((C.offers (C.left e q)).card:ℝ)+(C.offers (C.right e q)).card := by
  intro C
  have he : e∈physicalFace g T hw q := (mem_physicalFace g T hw q e).mpr ((mem_physicalCatalog g T hw q e).mp hq)
  have hCh := cutCatalog_children T.attach (physicalFace g T hw) (physicalFace_card g T hw) e q he
  change (physicalFace g T hw q).erase e={C.left e q,C.right e q} ∧ C.left e q≠C.right e q at hCh
  have hsub : ((univ : Finset (CutFace T)).filter fun τ=>degreeGateAttenuated e.1 q.1 τ.1) ⊆
      (C.offers (C.left e q))∪(C.offers (C.right e q)) := by
    intro τ hτ
    obtain ⟨_,x,hx,hxe,hxτ⟩ := (mem_filter.mp hτ).2
    have hxg : x∈g.toFinset := List.mem_toFinset.mpr (eligible_iff_edges.mp (hw q.1 q.2) x hx)
    let r : CutEdge g := ⟨x,hxg⟩
    have hrP : r∈physicalFace g T hw q := (mem_physicalFace g T hw q r).mpr (mem_faceEdges.mpr hx)
    have hr : r∈(physicalFace g T hw q).erase e :=
      mem_erase.mpr ⟨fun h=>hxe (congrArg Subtype.val h),hrP⟩
    rw [hCh.1] at hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    have hm : τ∈C.offers r := (mem_physicalCatalog g T hw τ r).mpr (mem_faceEdges.mpr hxτ)
    rcases hr with hl|hR
    · exact mem_union.mpr (Or.inl (hl ▸ hm))
    · exact mem_union.mpr (Or.inr (hR ▸ hm))
  have H := (Finset.card_le_card hsub).trans (card_union_le _ _)
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast H

end
end JSP960.BookPrivateCavity
