module

public import TrueFourCyclePassiveBasin
@[expose] public section

/-! Trim the actual birth log by real enrollment rank. At the first
extra's rank all retained pivots are ordinary, although the full
untrimmed log may grow arbitrarily from that extra. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

abbrev EarlyBirth {m : ℕ} (L : BirthLog m) (R : ℕ) := {i : Fin m // L.rank (L.label i) ≤ R}

def earlyBirthIndex {m : ℕ} (L : BirthLog m) (R : ℕ) :
    Fin (Fintype.card (EarlyBirth L R)) ≃ EarlyBirth L R :=
  (Fintype.equivFin (EarlyBirth L R)).symm

def trimBirthLog {m : ℕ} (L : BirthLog m) (R : ℕ) :
    BirthLog (Fintype.card (EarlyBirth L R)) := by
  classical
  let key := earlyBirthIndex L R
  refine { host := L.host
           seed := L.seed
           initial := L.initial
           label := fun i => L.label (key i).val
           parent := fun i => L.parent (key i).val
           rank := L.rank
           hostCanonical := L.hostCanonical
           seedWithin := L.seedWithin
           initRank := L.initRank
           labelInj := L.labelInj.comp (Subtype.val_injective.comp key.injective)
           twoParents := fun i => L.twoParents (key i).val
           freshRank := fun i => L.freshRank (key i).val
           rankInj := L.rankInj
           older := fun i => L.older (key i).val
           parentsEnrolled := ?_
           pivotInHost := fun i => L.pivotInHost (key i).val
           birthsInHost := ?_ }
  · intro i b
    rcases Finset.mem_union.mp (L.parentsEnrolled (key i).val b) with h | h
    · exact Finset.mem_union_left _ h
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      have hJ : L.rank (L.label j) ≤ R :=
        (hj ▸ (L.older (key i).val b).le).trans (key i).property
      let j' := key.symm ⟨j,hJ⟩
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨j',Finset.mem_univ _,(congrArg (fun q : EarlyBirth L R => L.label q.val)
        (key.apply_symm_apply ⟨j,hJ⟩)).trans hj⟩
  · intro e he
    obtain ⟨⟨i,b⟩,_,hi⟩ := Finset.mem_image.mp he
    exact L.birthsInHost (Finset.mem_image.mpr ⟨((key i).val,b),Finset.mem_univ _,hi⟩)

private theorem born_rank_eq_label {m : ℕ} (L : BirthLog m) (i : Fin m) (b : Bool) :
    L.resourceRank (bornResource L i b) = L.rank (L.label i) := by
  unfold bornResource
  rw [L.resourceRank_edge,max_eq_left (L.older i b).le]

theorem trimBirthLog_ordinary_iff {m : ℕ} (L : BirthLog m) (R : ℕ) (e : Edge) :
    e ∈ (trimBirthLog L R).ordinary ↔ e ∈ L.ordinary ∧ L.resourceRank e ≤ R := by
  classical
  let key := earlyBirthIndex L R
  let Q := trimBirthLog L R
  have hSeed (h : e ∈ L.seed) : L.resourceRank e ≤ R := by
    obtain ⟨_,he₁,he₂⟩ := Finset.mem_filter.mp (L.seedWithin h)
    unfold BirthLog.resourceRank
    simp [L.initRank _ he₁,L.initRank _ he₂]
  constructor
  · intro h
    rcases ordinary_is_seed_or_birth Q h with h | ⟨i,b,rfl⟩
    · exact ⟨Finset.mem_union_left _ h,hSeed h⟩
    · change bornResource L (key i).val b ∈ L.ordinary ∧
        L.resourceRank (bornResource L (key i).val b) ≤ R
      rw [born_rank_eq_label]
      exact ⟨bornResource_ordinary L _ _,(key i).property⟩
  · rintro ⟨h,hR⟩
    rcases ordinary_is_seed_or_birth L h with h | ⟨i,b,rfl⟩
    · exact Finset.mem_union_left _ h
    · rw [born_rank_eq_label] at hR
      let j := key.symm ⟨i,hR⟩
      have he : bornResource Q j b = bornResource L i b :=
        congrArg (fun q : EarlyBirth L R => bornResource L q.val b) (key.apply_symm_apply ⟨i,hR⟩)
      exact he ▸ bornResource_ordinary Q j b

theorem trimBirthLog_pivots_ordinary_at_unique_extra_rank {m : ℕ} (L : BirthLog m) (x : Edge)
    (hOne : L.extra ⊆ {x}) :
    let Q := trimBirthLog L (L.resourceRank x)
    ∀ i, pivotResource Q i ∈ Q.ordinary := by
  dsimp only
  let R := L.resourceRank x
  let key := earlyBirthIndex L R
  intro i
  let j := (key i).val
  change pivotResource L j ∈ (trimBirthLog L R).ordinary
  apply (trimBirthLog_ordinary_iff L R _).mpr
  have hp := L.resourceParent_birth j false
  have hf : bornResource L j false ∈ L.asResourceForest.nodes :=
    L.ordinaryWithin (bornResource_ordinary L j false)
  have hpMem : pivotResource L j ∈ L.asResourceForest.nodes :=
    L.asResourceForest.closed _ hf _ hp
  have hLt := L.asResourceForest.depth_strict _ hf _ hp
  change L.resourceRank (pivotResource L j) < L.resourceRank (bornResource L j false) at hLt
  rw [born_rank_eq_label] at hLt
  have hRank : L.resourceRank (pivotResource L j) < R := hLt.trans_le (key i).property
  refine ⟨?_,hRank.le⟩
  have hPar : pivotResource L j ∈ L.ordinary ∪ L.extra := by
    rw [L.enrolled_partition]
    exact hpMem
  rcases Finset.mem_union.mp hPar with hO | hX
  · exact hO
  · have heq := Finset.mem_singleton.mp (hOne hX)
    rw [heq] at hRank
    exact False.elim ((lt_irrefl R) hRank)

end
end JSP960.TrueFourCycle

