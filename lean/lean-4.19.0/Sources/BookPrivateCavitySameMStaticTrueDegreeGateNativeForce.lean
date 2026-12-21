module

public import BookPrivateCavitySameMStaticTrueDegreeGateForceBound
public import BookPrivateCavityHost
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped ENNReal BigOperators Topology Classical
noncomputable section

theorem degree_gate_physical_catalog_incident (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) :
    let C := physicalCatalog g T hw
    ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q) := by
  intro C e q hq
  exact cutCatalog_incidence T.attach (physicalFace g T hw) (physicalFace_card g T hw) e q hq

theorem degree_gate_physical_child_support (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T) (a : ℝ≥0∞) :
    let C := physicalCatalog g T hw
    ∀ e q,q∈C.offers e→C.degreeGateChildWeight τ a e q≠1→degreeGateAttenuated e.1 q.1 τ.1 := by
  intro C e q hq h
  have he : e∈physicalFace g T hw q := (mem_physicalFace g T hw q e).mpr ((mem_physicalCatalog g T hw q e).mp hq)
  have hCh := cutCatalog_children T.attach (physicalFace g T hw) (physicalFace_card g T hw) e q he
  dsimp only at hCh
  change (physicalFace g T hw q).erase e={C.left e q,C.right e q} ∧ C.left e q≠C.right e q at hCh
  have hD (r : CutEdge g) (hr : r∈(physicalFace g T hw q).erase e) (ht : τ∈C.privateOffers r (some q)) :
      degreeGateAttenuated e.1 q.1 τ.1 := by
    have Hq : τ∈(C.offers r).erase q := ht
    exact ⟨fun h=> (mem_erase.mp Hq).1 (Subtype.ext h.symm),
      r.1,mem_faceEdges.mp ((mem_physicalFace g T hw q r).mp (mem_of_mem_erase hr)),
      fun h=>(mem_erase.mp hr).1 (Subtype.ext h),
      mem_faceEdges.mp ((mem_physicalCatalog g T hw τ r).mp (mem_of_mem_erase Hq))⟩
  unfold Catalog.degreeGateChildWeight at h
  dsimp only at h
  by_cases hL : τ∈C.privateOffers (C.left e q) (some q)
  · exact hD _ (by rw [hCh.1]; simp) hL
  by_cases hR : τ∈C.privateOffers (C.right e q) (some q)
  · exact hD _ (by rw [hCh.1]; simp) hR
  exact False.elim (h (by simp [hL,hR]))

theorem degree_gate_physical_incidence_sparse (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T) (a : ℝ≥0∞) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    ∀ e,(((C.degreeGateIncidence H).faces e).filter
      (fun i=>C.degreeGateIncidenceWeight τ a i≠1)).card≤3 := by
  intro C H e
  let D := ((C.degreeGateIncidence H).faces e).filter (fun i=>C.degreeGateIncidenceWeight τ a i≠1)
  let R := T.filter (fun t=>e.1∈t.edges∧degreeGateAttenuated e.1 t τ.1)
  have hRow (i : C.GateMark) (hi : i∈D) : i.1.1=e := by
    exact degree_gate_incidence_face_row C H e i (mem_filter.mp hi).1
  let f (i : {i // i∈D}) : {q // q∈R} := by
    refine ⟨i.1.1.2.1,?_⟩
    have hF : i.1.1.2∈C.offers e := (hRow i.1 i.2) ▸ i.1.2
    have hNot : C.degreeGateChildWeight τ a e i.1.1.2≠1 :=
      (hRow i.1 i.2) ▸ (mem_filter.mp i.2).2
    exact mem_filter.mpr ⟨i.1.1.2.2,mem_faceEdges.mp ((mem_physicalCatalog g T hw _ _).mp hF),
      degree_gate_physical_child_support g T hw τ a e _ hF hNot⟩
  have hInj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext ((hRow i.1 i.2).trans (hRow j.1 j.2).symm)
      (Subtype.ext (show i.1.1.2.1=j.1.1.2.1 from congrArg (fun q : {q // q∈R}=>q.1) h))
  have hCard := Fintype.card_le_of_injective f hInj
  simp only [Fintype.card_coe] at hCard
  exact hCard.trans (degree_gate_attenuation_row_card T e.1 τ.1)
end
end JSP960.BookPrivateCavity
