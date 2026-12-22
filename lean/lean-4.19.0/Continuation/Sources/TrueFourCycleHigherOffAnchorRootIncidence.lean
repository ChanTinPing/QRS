module

public import TrueFourCycleHigherOffBirthAnchor
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped Classical
noncomputable section

def higherOffIncident (x : ℕ) (e : Edge) : Prop := x=e.1 ∨ x=e.2

theorem higher_off_incident_edge_iff (x a b : ℕ) :
    higherOffIncident x (edge a b) ↔ x=a ∨ x=b := by
  rcases le_total a b with h|h
  · simp [higherOffIncident,edge_of_le h]
  · rw [edge_comm a b,edge_of_le h]
    simp [higherOffIncident,or_comm]

theorem higher_off_anchor_seed {m : ℕ} (L : BirthLog m) {e : Edge} (he : e∈L.seed) :
    higherOffBirthAnchor L e=e := by
  rw [higherOffBirthAnchor, dite_eq_left (L.ordinaryWithin (Finset.mem_union_left _ he)),
    seed_resource_parent_none L he]

/-- A seed corner incident to an ordinary physical resource is incident
to the resource's final anchor. This is the literal rank induction,
not a hypothesis about preassigned logical root colors. -/
theorem higher_off_anchor_contains_seed_corner {m : ℕ} (L : BirthLog m)
    (x : ℕ) (hx : x∈L.initial) (e : Edge)
    (he : e∈within L.enrolled L.host) (hxe : higherOffIncident x e) :
    higherOffIncident x (higherOffBirthAnchor L e) := by
  generalize hR : L.resourceRank e = r
  induction r using Nat.strong_induction_on generalizing e with
  | ind r ih =>
    by_cases hExtra : e∈L.extra
    · have hn : L.resourceParent e=none := by
        unfold BirthLog.resourceParent
        split
        · rename_i hSome
          obtain ⟨⟨i,b⟩,hB⟩ := hSome
          have hOrd := L.bornEdge_ordinary i b
          change edge (L.label i) (L.parent i b)∈L.ordinary at hOrd
          exact (((Finset.mem_sdiff.mp hExtra).2) (hB ▸ hOrd)).elim
        · rfl
      rw [higherOffBirthAnchor,dite_eq_left he,hn]
      exact hxe
    have hOrd : e∈L.ordinary := by
      have h := he
      rw [←L.enrolled_partition] at h
      exact (Finset.mem_union.mp h).resolve_right hExtra
    rcases ordinary_is_seed_or_birth L hOrd with hSeed|⟨i,b,rfl⟩
    · rwa [higher_off_anchor_seed L hSeed]
    · have hX : x=L.parent i b := by
        change higherOffIncident x (edge (L.label i) (L.parent i b)) at hxe
        rcases (higher_off_incident_edge_iff ..).mp hxe with hBorn|hParent
        · exact ((birth_label_not_initial L i) (hBorn ▸ hx)).elim
        · exact hParent
      let p := pivotResource L i
      have hp := L.resourceParent_birth i b
      have hPw : p∈within L.enrolled L.host := L.asResourceForest.closed _ he p hp
      have hPr : L.resourceRank p<r := hR ▸ L.asResourceForest.depth_strict _ he p hp
      have hXp : higherOffIncident x p := by
        change higherOffIncident x (edge (L.parent i false) (L.parent i true))
        apply (higher_off_incident_edge_iff ..).mpr
        cases b <;> simp_all
      rw [higher_off_birth_anchor_born L i b]
      exact ih (L.resourceRank p) hPr p hPw hXp rfl

#print axioms higher_off_anchor_contains_seed_corner
end
end JSP960.TrueFourCycle
