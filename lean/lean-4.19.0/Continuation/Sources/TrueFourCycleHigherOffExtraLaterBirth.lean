module

public import TrueFourCycleHigherOffExceptionalHome
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped Classical
noncomputable section

private theorem higher_backSlot_of_ordinary_edge {m : ℕ} (L : BirthLog m)
    (i : Fin m) (u : ℕ) (hu : L.rank u<L.rank (L.label i))
    (hO : edge u (L.label i)∈L.ordinary) : u∈L.backSlots (L.label i) := by
  rcases L.asEnrollment.ordinaryShape u (L.label i) hO with hSeed|hOld|hNew
  · exact ((birth_label_not_initial L i) (seed_endpoints_initial L hSeed (by simp))).elim
  · exact hOld.2
  · have hRank := hNew.1
    change L.rank (L.label i)<L.rank u at hRank
    omega

theorem higher_off_later_common_corner_uses_extra_base {m : ℕ} (L : BirthLog m)
    (i : Fin m) (u v : ℕ) (hne : u≠v)
    (hu : L.rank u<L.rank (L.label i)) (hv : L.rank v<L.rank (L.label i))
    (huO : edge u (L.label i)∈L.ordinary) (hvO : edge v (L.label i)∈L.ordinary) :
    pivotResource L i=edge u v := by
  have huB := higher_backSlot_of_ordinary_edge L i u hu huO
  have hvB := higher_backSlot_of_ordinary_edge L i v hv hvO
  rw [L.backSlots_at_birth i] at huB hvB
  simp only [Finset.mem_insert,Finset.mem_singleton] at huB hvB
  change edge (L.parent i false) (L.parent i true)=edge u v
  rcases huB with h1|h1 <;> rcases hvB with h2|h2
  · exact (hne (h1.trans h2.symm)).elim
  · exact congrArg₂ edge h1.symm h2.symm
  · exact (congrArg₂ edge h2.symm h1.symm).trans (edge_comm v u)
  · exact (hne (h1.trans h2.symm)).elim

theorem higher_off_anchor_is_seed_or_extra {m : ℕ} (L : BirthLog m) (e : Edge)
    (he : e∈within L.enrolled L.host) :
    higherOffBirthAnchor L e∈L.seed ∨ higherOffBirthAnchor L e∈L.extra := by
  generalize hR : L.resourceRank e = r
  induction r using Nat.strong_induction_on generalizing e with
  | ind r ih =>
    by_cases hExtra : e∈L.extra
    · have hn : L.resourceParent e=none := by
        unfold BirthLog.resourceParent
        split
        · rename_i hSome
          obtain ⟨⟨i,b⟩,hB⟩ := hSome
          have hOrd := bornResource_ordinary L i b
          change edge (L.label i) (L.parent i b)∈L.ordinary at hOrd
          exact (((Finset.mem_sdiff.mp hExtra).2) (hB ▸ hOrd)).elim
        · rfl
      rw [higherOffBirthAnchor, dite_eq_left he, hn]
      exact Or.inr hExtra
    have hOrd : e∈L.ordinary := by
      have hh := he
      rw [←L.enrolled_partition] at hh
      exact (Finset.mem_union.mp hh).resolve_right hExtra
    rcases ordinary_is_seed_or_birth L hOrd with hSeed|⟨i,b,rfl⟩
    · rw [higher_off_anchor_seed L hSeed]
      exact Or.inl hSeed
    · let p := pivotResource L i
      have hp := L.resourceParent_birth i b
      have hPw : p∈within L.enrolled L.host := L.asResourceForest.closed _ he p hp
      have hPr : L.resourceRank p<r := hR ▸ L.asResourceForest.depth_strict _ he p hp
      rw [higher_off_birth_anchor_born L i b]
      exact ih (L.resourceRank p) hPr p hPw rfl

theorem higher_off_anchor_rank_le {m : ℕ} (L : BirthLog m) (e : Edge) :
    L.resourceRank (higherOffBirthAnchor L e)≤L.resourceRank e := by
  generalize hR : L.resourceRank e=r
  induction r using Nat.strong_induction_on generalizing e with
  | ind r ih =>
    by_cases he : e∈within L.enrolled L.host
    · cases hp : L.resourceParent e with
      | none => rw [higherOffBirthAnchor,dite_eq_left he,hp,hR]
      | some p =>
        rw [higher_off_birth_anchor_parent L he hp]
        have hPr : L.resourceRank p<r := hR ▸ L.asResourceForest.depth_strict e he p hp
        exact (ih (L.resourceRank p) hPr p rfl).trans hPr.le
    · rw [higherOffBirthAnchor,dite_eq_right he,hR]

theorem higher_off_home_before_extra_is_seed {m : ℕ} (L : BirthLog m)
    (u v : ℕ) (hOrder : L.rank u≤L.rank v) (hx : L.extra={edge u v})
    (i : Fin m) (hi : L.rank (L.label i)≤L.rank v) :
    higherOffBirthAnchor L (pivotResource L i)∈L.seed := by
  let p := pivotResource L i
  have hp : p∈within L.enrolled L.host := L.asResourceForest.closed _
    (L.ordinaryWithin (bornResource_ordinary L i false)) _ (L.resourceParent_birth i false)
  have hPr : L.resourceRank p<L.rank (L.label i) := by
    change L.resourceRank (edge (L.parent i false) (L.parent i true))<_
    rw [L.resourceRank_edge,max_lt_iff]
    exact ⟨L.older i false,L.older i true⟩
  refine (higher_off_anchor_is_seed_or_extra L p hp).resolve_right ?_
  intro hE
  rw [hx, Finset.mem_singleton] at hE
  have hn := higher_off_anchor_rank_le L p
  rw [hE,L.resourceRank_edge,max_eq_right hOrder] at hn
  omega

#print axioms higher_off_home_before_extra_is_seed
#print axioms higher_off_anchor_is_seed_or_extra
#print axioms higher_off_later_common_corner_uses_extra_base
end
end JSP960.TrueFourCycle
