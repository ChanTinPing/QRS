module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostStrongPrefixGuard
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPrefixSemigroup
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_true_moving_live_rows (N r i : ℕ) (a : ℝ) (G : Graph)
    (hg : degreeGateStrongPrefix N r a i G) :
    let δ := bflSignedWeight canonicalBFLM 1 0 * sharedBFLζ N canonicalBFLM canonicalBFLGamma i
    let D := wheelCutDensity N (lowerCommonM₀ N) i
    ∀ e : CutEdge G, |((edgeHitChoices (liveProposals (physicalCompleteOffers N) G) e.val).card:ℝ)-D|≤δ*D := by
  intro δ D e
  have hG := (complete_accepted_geometry hg.1.1.1.2.1).2.2
  have hMem : e.val ∈ G := List.mem_toFinset.mp e.2
  have hl := hG e.val hMem
  let u : Fin N := ⟨e.val.1,hl.1.trans hl.2⟩
  let v : Fin N := ⟨e.val.2,hl.2⟩
  have huv : u≠v := fun h=>hl.1.ne (congrArg Fin.val h)
  have he : canonicalEdge u.val v.val=e.val := by
    change (min e.val.1 e.val.2,max e.val.1 e.val.2)=e.val
    rw [min_eq_left hl.1.le,max_eq_right hl.1.le]
  have hD : sharedBFLD N i=D := by
    dsimp [D]
    rw [lowerCommonM₀_matches_completeMass, wheel_completeMass_choose]
    rfl
  have hM : ¬degreeGateMovingBad N i G := fun h=>hg.2 (Or.inl h)
  have hRow := le_of_not_gt (fun h=>hM ⟨u,v,huv,h⟩)
  rw [he,hD,allPairWedges_eq_live _ _ _ hMem,←incidence_live_eq_tracking,incidence_eq_edgeHitChoices] at hRow
  exact hRow

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
