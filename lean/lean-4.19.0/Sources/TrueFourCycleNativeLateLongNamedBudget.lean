module

public import TrueFourCycleNativeLateNamedCoverage
public import TrueFourCycleNativeLateChainInterleavings
@[expose] public section

/-! Finite bookkeeping for arbitrarily long named cones. The
availability/route intersection loses only a bounded number of
named slots. Encoding all decisions takes a constant alphabet
per ordinal, not a permutation or a separate host-label choice. -/
namespace JSP960.TrueFourCycle
noncomputable section

def LongConeNamedPlan (L : ℕ) : Type :=
  Fin L → Unit ⊕ (Fin 6 ⊕ (Bool × Bool × Bool × Bool))

instance (L : ℕ) : Fintype (LongConeNamedPlan L) :=
  inferInstanceAs (Fintype (Fin L → Unit ⊕ (Fin 6 ⊕ (Bool × Bool × Bool × Bool))))

theorem arbitrarily_long_cone_named_plan_count (L : ℕ) :
    Fintype.card (LongConeNamedPlan L)=23^L := by
  change Fintype.card (Fin L → Unit ⊕ (Fin 6 ⊕ (Bool × Bool × Bool × Bool)))=23^L
  simp

theorem named_old_plus_usable_fresh_loses_at_most_114
    {L : ℕ} (old fresh keep : Finset (Fin L))
    (hDis : Disjoint old fresh) (hOld : (Finset.univ\(old∪fresh)).card≤112)
    (hKeep : (Finset.univ\keep).card≤2) :
    Disjoint old (fresh∩keep) ∧ L≤old.card+(fresh∩keep).card+114 := by
  classical
  have hD := hDis.mono_right (Finset.inter_subset_left : fresh∩keep⊆fresh)
  refine ⟨hD,?_⟩
  have hS : Finset.univ\(old∪(fresh∩keep))⊆
      (Finset.univ\(old∪fresh))∪(Finset.univ\keep) := by
    intro a ha
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp ha
    by_cases hk : a∈keep
    · apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨hu,?_⟩
      intro h
      rcases Finset.mem_union.mp h with hold|hf
      · exact hn (Finset.mem_union_left _ hold)
      · exact hn (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hf,hk⟩))
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu,hk⟩)
  have h := (Finset.card_le_card hS).trans (Finset.card_union_le _ _)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_union_of_disjoint hD,
    Finset.card_univ,Fintype.card_fin] at h
  omega

theorem mixed_long_paid_depth_from_original_three_lengths
    (L b s oldNamed newNamed oldPrivate newPrivate : ℕ)
    (hNamed : L≤oldNamed+newNamed+114)
    (hOld : b≤oldPrivate+440) (hNew : s≤newPrivate+3) :
    L+b+s-(557:ℕ)≤oldNamed+newNamed+oldPrivate+newPrivate := by omega

end
end JSP960.TrueFourCycle
