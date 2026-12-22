module

public import TrueFourCycleHigherOffAnchorRootIncidence
public import TrueFourCycleHigherOffInducedEnabled
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped Classical
noncomputable section

/-- Every incidence of an already born nonroot in the real pre-extra
scaffold has its home color. Closing an old read cannot change it:
either this is one of the two birth edges, or a later birth's base
still contains the old vertex and has strictly smaller resource rank. -/
theorem higher_off_anchor_before_extra_has_home {m : ℕ} (L : BirthLog m)
    (u v : ℕ) (hOrder : L.rank u≤L.rank v) (hExtra : L.extra={edge u v})
    (i : Fin m) (e : Edge) (he : e∈L.ordinary)
    (hBefore : L.resourceRank e≤L.rank v)
    (hX : higherOffIncident (L.label i) e) :
    higherOffBirthAnchor L e=higherOffBirthAnchor L (pivotResource L i) := by
  generalize hR : L.resourceRank e = r
  induction r using Nat.strong_induction_on generalizing e with
  | ind r ih =>
    rcases ordinary_is_seed_or_birth L he with hSeed|⟨j,b,rfl⟩
    · have hEnd : L.label i∈L.initial := by
        rcases hX with h|h <;> rw [h]
        · exact (Finset.mem_filter.mp (L.seedWithin hSeed)).2.1
        · exact (Finset.mem_filter.mp (L.seedWithin hSeed)).2.2
      exact ((birth_label_not_initial L i) hEnd).elim
    · have hBornRank : L.resourceRank (bornResource L j b)=L.rank (L.label j) := by
        change L.resourceRank (edge (L.label j) (L.parent j b))=_
        rw [L.resourceRank_edge,max_eq_left (L.older j b).le]
      change higherOffIncident (L.label i) (edge (L.label j) (L.parent j b)) at hX
      rcases (higher_off_incident_edge_iff ..).mp hX with hEq|hParent
      · have hij := L.labelInj hEq
        subst j
        exact higher_off_birth_anchor_born L i b
      · let p := pivotResource L j
        have hP : p≠edge u v := higher_sole_extra_parent_not_extra_before_endpoint L u v
          hOrder j (hBornRank ▸ hBefore)
        have hp := L.resourceParent_birth j b
        have hIn := L.ordinaryWithin (L.bornEdge_ordinary j b)
        have hPw : p∈within L.enrolled L.host := L.asResourceForest.closed _ hIn p hp
        have hPr : L.resourceRank p<r := hR ▸ L.asResourceForest.depth_strict _ hIn p hp
        have hPO : p∈L.ordinary := by
          rw [←L.enrolled_partition,hExtra] at hPw
          exact (Finset.mem_union.mp hPw).resolve_right (by simpa using hP)
        have hPX : higherOffIncident (L.label i) p := by
          change higherOffIncident (L.label i) (edge (L.parent j false) (L.parent j true))
          apply (higher_off_incident_edge_iff ..).mpr
          cases b <;> simp_all
        rw [higher_off_birth_anchor_born L j b]
        exact ih (L.resourceRank p) hPr p hPO (by omega) hPX rfl

#print axioms higher_off_anchor_before_extra_has_home
end
end JSP960.TrueFourCycle
