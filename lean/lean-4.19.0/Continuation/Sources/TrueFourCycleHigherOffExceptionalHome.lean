module

public import TrueFourCycleHigherOffAnchorBirthIncidence
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped Classical
noncomputable section

/-- The only non-birth faces joining the extra anchor to ordinary colors
go through an earlier parent corner of the later extra endpoint. Their
v-side ordinary edge always has the v-home. -/
theorem higher_off_one_extra_exceptional_v_home {m : ℕ} (L : BirthLog m)
    (i : Fin m) (u z : ℕ) (U : Offer)
    (hRank : L.rank u≤L.rank (L.label i))
    (hExtra : L.extra={edge u (L.label i)})
    (hu : u∈faceVerts U) (hv : L.label i∈faceVerts U) (hz : z∈faceVerts U)
    (huv : u≠L.label i) (huz : u≠z) (hvz : L.label i≠z)
    (hEn : enabled L.seed U=true) (hBirth : ¬L.asEnrollment.birthFace U)
    (huzO : edge u z∈L.ordinary) (hvzO : edge (L.label i) z∈L.ordinary) :
    z∈L.backSlots (L.label i) ∧
      higherOffBirthAnchor L (edge (L.label i) z)=
        higherOffBirthAnchor L (pivotResource L i) := by
  have hzB : z∈L.backSlots (L.label i) := by
    exact one_extra_backwards (E:=L.asEnrollment) hu hv hz huv huz hvz hRank
      hEn hBirth huzO hvzO
  have hzR : L.rank z<L.rank (L.label i) := by
    rw [L.backSlots_at_birth i] at hzB
    simp only [Finset.mem_insert,Finset.mem_singleton] at hzB
    rcases hzB with rfl|rfl
    · exact L.older i false
    · exact L.older i true
  refine ⟨hzB,higher_off_anchor_before_extra_has_home L u (L.label i)
    hRank hExtra i _ hvzO ?_ ((higher_off_incident_edge_iff ..).mpr (Or.inl rfl))⟩
  rw [L.resourceRank_edge,max_eq_left hzR.le]

#print axioms higher_off_one_extra_exceptional_v_home
end
end JSP960.TrueFourCycle
