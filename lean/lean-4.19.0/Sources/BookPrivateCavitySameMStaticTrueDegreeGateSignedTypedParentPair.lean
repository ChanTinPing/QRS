module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTypedIncidence
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedParentPair
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_exact_parent_count (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (e : CutEdge g) (q : CutFace T)
    (hq : q∈(physicalCatalog g T hw).offers e) :
    let C := physicalCatalog g T hw
    let k : CutEdge g→CutFace T→ℝ := fun i τ=>if degreeGateAttenuated i.1 q.1 τ.1 then 1 else 0
    (∑ τ,k e τ*(k e τ+k (C.left e q) τ+k (C.right e q) τ))=
      2*(((C.offers (C.left e q)).card:ℝ)+(C.offers (C.right e q)).card-2) := by
  intro C k
  have h := degree_gate_physical_triangle_labelled g T hw e q hq
  change q.1.edges.toFinset={e.1,(C.left e q).1,(C.right e q).1} ∧ _ at h
  have heL : e.1≠(C.left e q).1 := fun hx=>h.2.1 (Subtype.ext hx)
  have heR : e.1≠(C.right e q).1 := fun hx=>h.2.2.1 (Subtype.ext hx)
  have hLR : (C.left e q).1≠(C.right e q).1 := fun hx=>h.2.2.2 (Subtype.ext hx)
  have hl : (C.left e q).1∈q.1.edges := List.mem_toFinset.mp (by rw [h.1]; simp)
  have hr : (C.right e q).1∈q.1.edges := List.mem_toFinset.mp (by rw [h.1]; simp)
  have hkids (x : Edge) (hx : x∈q.1.edges) (hxe : x≠e.1) :
      x=(C.left e q).1 ∨ x=(C.right e q).1 := by
    have hh := List.mem_toFinset.mpr hx
    rw [h.1] at hh
    simpa [hxe] using hh
  have hCount := degree_gate_exact_parent_count T q.1 q.2 e.1 (C.left e q).1 (C.right e q).1 heL heR hLR hl hr hkids
  have hSum (τ : CutFace T) :
      k e τ+k (C.left e q) τ+k (C.right e q) τ =
        ∑ b∈q.1.edges.toFinset,if degreeGateAttenuated b q.1 τ.1 then (1:ℝ) else 0 := by
    rw [h.1,sum_insert (by simp [heL,heR]),sum_insert (by simp [hLR]),sum_singleton]
    dsimp [k]
    ring
  simp_rw [hSum]
  rw [degree_gate_physical_offer_support_card g T hw,degree_gate_physical_offer_support_card g T hw]
  change (∑ τ : CutFace T,(if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0)*
      (∑ b∈q.1.edges.toFinset,if degreeGateAttenuated b q.1 τ.1 then (1:ℝ) else 0)) = _
  rw [univ_eq_attach,sum_attach T (fun τ : Offer=>(if degreeGateAttenuated e.1 q.1 τ then (1:ℝ) else 0)*(∑ b∈q.1.edges.toFinset,if degreeGateAttenuated b q.1 τ then (1:ℝ) else 0))]
  exact hCount

end
end JSP960.BookPrivateCavity
