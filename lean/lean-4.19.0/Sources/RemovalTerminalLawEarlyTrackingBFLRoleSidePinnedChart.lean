module

public import RemovalTerminalLawEarlyTrackingBFLRoleFanPhysical
public import BookPrivateCavityBFLForwardSideChart
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity

/-- The probabilistic forward fan estimator and the signed role
factorization use the exact same fixed vertices in the regular case. -/
theorem bflRole_regular_pinned_chart (p : List LadderLetter) (s t : LadderState) (k b : ℕ)
    (hp : ladderRun emptyLadder p=some s) (hpn : p≠[])
    (hℓ : b<s.last-1) (hO : s.other=some b)
    (hr : ladderRun s (.one::List.replicate k .zero)=some t) :
    let hb : 2≤s.last := by
      have h := (ladder_count_exponents s p hp).1
      have := List.length_pos_iff.mpr hpn
      omega
    let F := regularForwardSideFan s.last b k hb hℓ
    let I := regularRoleRoots (s.last-1) k
    0∈I ∧ 1∈I ∧ F.RootCompatible I ∧ forwardCoreTests t I=F.edges ∧
       I ∪ (Finset.univ : Finset (Fin (k+1))).image F.label = Finset.range (t.last+1) := by
  dsimp only
  have hs : LadderGood s := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hp).1
  have hL := (ladderRun_good_count _ _ _ hs hr).2.1
  simp only [List.length_cons,List.length_replicate] at hL
  have hS : 2≤s.last := by
    have h := (ladder_count_exponents s p hp).1
    have := List.length_pos_iff.mpr hpn
    omega
  have hI : regularRoleRoots (s.last-1) k=Finset.range s.last ∪ {s.last+k+1} := by
    unfold regularRoleRoots
    rw [show s.last-1+1=s.last by omega, show s.last-1+k+2=s.last+k+1 by omega]
  rw [hI]
  refine ⟨Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)),
    Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)),
    regularForwardSide_roots_compatible s.last b k hS hℓ,
    regularForwardSide_actual_core p s t k b hp hpn hℓ hO hr,?_⟩
  rw [show t.last+1=s.last+k+2 by omega]
  exact regularForwardSide_labels_partition s.last b k hS hℓ

/-- Exceptional side-roster root equality, including the marked skipped
label that is counted in the real two-escape comparison proxy. -/
theorem bflRole_exceptional_pinned_chart (s t : LadderState) (k : ℕ)
    (hs : LadderGood s) (hr : ladderRun s (.escape::.one::.one::.one::List.replicate k .zero)=some t) :
    let F := exceptionalForwardSideFan s.last k
    let I := exceptionalRoleRoots s.last k
    0∈I ∧ 1∈I ∧ F.RootCompatible I ∧ forwardCoreTests t I=F.edges ∧
       I ∪ (Finset.univ : Finset (Fin (k+2))).image F.label = Finset.range (t.last+1) := by
  dsimp only
  have hL := (ladderRun_good_count _ _ _ hs hr).2.1
  simp only [List.length_cons,List.length_replicate] at hL
  have hS := hs.1
  unfold exceptionalRoleRoots
  refine ⟨Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)),
    Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)),
    exceptionalForwardSide_roots_compatible _ _,exceptionalForwardSide_actual_core s t k hs hr,?_⟩
  rw [show t.last+1=s.last+k+5 by omega]
  exact exceptionalForwardSide_labels_partition s.last k

end JSP960.RemovalTerminalLaw
