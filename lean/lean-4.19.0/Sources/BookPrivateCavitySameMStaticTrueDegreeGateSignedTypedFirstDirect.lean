module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTypedIncidence
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_physical_direct_local (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (e : CutEdge g) (τ q : CutFace T)
    (hq : q∈(physicalCatalog g T hw).offers e) :
    let C := physicalCatalog g T hw
    (if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0) =
      degreeGateIncWeight τ.1 (C.left e q).1+degreeGateIncWeight τ.1 (C.right e q).1-
        (if q=τ then 2 else 0) := by
  intro C
  have h := degree_gate_physical_triangle_labelled g T hw e q hq
  change q.1.edges.toFinset={e.1,(C.left e q).1,(C.right e q).1} ∧
    e≠C.left e q ∧ e≠C.right e q ∧ C.left e q≠C.right e q at h
  let l := (C.left e q).1
  let r := (C.right e q).1
  have hl : l∈q.1.edges := by
    apply List.mem_toFinset.mp
    rw [h.1]
    simp [l]
  have hr : r∈q.1.edges := by
    apply List.mem_toFinset.mp
    rw [h.1]
    simp [r]
  have heL : l≠e.1 := fun hz=>h.2.1 (Subtype.ext hz.symm)
  have heR : r≠e.1 := fun hz=>h.2.2.1 (Subtype.ext hz.symm)
  have hLR : l≠r := fun hz=>h.2.2.2 (Subtype.ext hz)
  by_cases hqτ : q=τ
  · have hPhys : q.1=τ.1 := congrArg Subtype.val hqτ
    have hOff : ¬degreeGateAttenuated e.1 q.1 τ.1 := fun x=>x.1 hPhys
    change (if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0)=
      degreeGateIncWeight τ.1 l+degreeGateIncWeight τ.1 r-(if q=τ then 2 else 0)
    rw [ite_eq_right hOff,ite_eq_left hqτ,←hPhys]
    norm_num [degreeGateIncWeight,hl,hr]
  · have hPhys : q.1≠τ.1 := fun hz=>hqτ (Subtype.ext hz)
    have hAct : degreeGateAttenuated e.1 q.1 τ.1 ↔ l∈τ.1.edges ∨ r∈τ.1.edges := by
      constructor
      · rintro ⟨_,x,hx,hxe,hxτ⟩
        have hx' := List.mem_toFinset.mpr hx
        rw [h.1] at hx'
        change x∈{e.1,l,r} at hx'
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx'
        rcases hx' with h'|h'|h'
        · exact False.elim (hxe h')
        · exact Or.inl (h' ▸ hxτ)
        · exact Or.inr (h' ▸ hxτ)
      · rintro (h'|h')
        · exact ⟨hPhys,l,hl,heL,h'⟩
        · exact ⟨hPhys,r,hr,heR,h'⟩
    have hExc : ¬(l∈τ.1.edges ∧ r∈τ.1.edges) :=
      fun hr'=>hLR (degree_gate_affected_unique_child q.1 τ.1 hPhys l r hl hr hr'.1 hr'.2)
    change (if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0)=
      degreeGateIncWeight τ.1 l+degreeGateIncWeight τ.1 r-(if q=τ then 2 else 0)
    rw [hAct,ite_eq_right hqτ,sub_zero]
    by_cases hLeft : l∈τ.1.edges
    · have hRight : r∉τ.1.edges := fun z=>hExc ⟨hLeft,z⟩
      simp [degreeGateIncWeight,hLeft,hRight]
    · by_cases hRight : r∈τ.1.edges <;> simp [degreeGateIncWeight,hLeft,hRight]

theorem degree_gate_signed_physical_direct_first (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T) (e : CutEdge g) (h : ℝ) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    let w : CutEdge g→ℝ := fun e=>degreeGateIncWeight τ.1 e.1
    (∑ q∈C.offers e,if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0)/h =
      A w e-(2/h)*w e := by
  intro C H A w
  have hwband : (∑ q∈C.offers e,if q=τ then (2:ℝ) else 0)=2*w e := by
    rw [sum_ite_eq']
    have hτ : τ∈C.offers e ↔ e.1∈τ.1.edges := by
      rw [mem_physicalCatalog,mem_faceEdges]
    by_cases hIn : τ∈C.offers e
    · simp [hIn,hτ.mp hIn,w,degreeGateIncWeight]
    · have hOut : e.1∉τ.1.edges := fun z=>hIn (hτ.mpr z)
      simp [hIn,hOut,w,degreeGateIncWeight]
  unfold A
  rw [PrivateIncidence.transition_apply,degree_gate_incidence_sum]
  change (∑ q∈C.offers e,if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0)/h=
    (∑ q∈(C.offers e).attach,(w (C.left e q.1)+w (C.right e q.1)))/h-(2/h)*w e
  rw [sum_attach (C.offers e) (fun q=>w (C.left e q)+w (C.right e q))]
  have hf : (∑ q∈C.offers e,if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0)=
      (∑ q∈C.offers e,(w (C.left e q)+w (C.right e q)-(if q=τ then 2 else 0))) :=
    sum_congr rfl (fun q hq=>degree_gate_signed_physical_direct_local g T hw e τ q hq)
  rw [hf,sum_sub_distrib,hwband]
  ring

end
end JSP960.BookPrivateCavity
