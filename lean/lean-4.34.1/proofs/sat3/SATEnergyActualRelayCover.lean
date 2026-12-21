module

public import SATEnergyActualDeletedClock
@[expose] public section

/-!
# The literal one-round false request and its paid marked occurrence

The disjunction owns exactly one original opposite-sign clause per
non-proposal sender. Before charging that occurrence, the same
realized off-path half was already soft and still unset. This is a
pointwise statement on actual histories, before averaging.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

theorem rootFalseRequest_split (w : RootClockWorld) (i : Fin 3) (L r : ℕ)
    (_hr : r<L) :
    trueCavityReq w (actualClockHistory w L) none i r false ↔
      trueProposal w (i,[]) r false ∨
        ∃ n,n < (actualArm (tripleBareAt w.1.1 i) true).1 ∧
          actualClockHistory w L (some ((i,[]),true,n),0) r := by
  constructor
  · rintro (hp|⟨e,he,hf⟩)
    · exact Or.inl hp
    · have hparent : namedParentClause (namedRootPort none i).1 = none := rfl
      obtain ⟨v,s,n,hcl,_,hj⟩ := makesValue_from_up e (none,i) false hparent he
      have hv1 : (namedRootPort e.1 e.2).1 = (i,[]) := he.2.1
      have he0 : e.2=0 := Fin.ext hj
      rw [hcl,he0] at hv1
      have hv : v=(i,[]) := by simpa only [namedRootPort,Fin.val_zero,ite_true] using hv1
      subst v
      have hsg : (namedRootPort e.1 e.2).2 = false := he.2.2
      rw [hcl,he0] at hsg
      have hs : s=true := by cases s <;> simp [namedRootPort] at hsg ⊢
      subst s
      have heq : e = (some ((i,[]),true,n),0) := Prod.ext hcl he0
      rw [heq] at hf
      have hex : rootClauseExists w.1.1 (some ((i,[]),true,n)) := by
        by_contra hc
        exact absentClause_clockStream w _ 0 hc L r hf
      exact Or.inr ⟨n,hex.2,hf⟩
  · rintro (hp|⟨n,_,hf⟩)
    · exact Or.inl hp
    · apply Or.inr
      refine ⟨(some ((i,[]),true,n),0),?_,hf⟩
      simp [makesValue,namedRootPort,frameBit]

theorem actualDeletedSoftClock_unset (p : WholeStar) (e : WholeClauseHalf)
    (r : ChildHistoryFamily (gatherStar (appendOpposite p e))) (Z : HalfClockLabels)
    (i : Fin 3) (L : ℕ) (hs : trueSoft (starClockWorld i _ r Z) none i)
    (hu : isolatedClock i L (gatherStar (appendOpposite p e),assembledHalf _ r,Z) = L) :
    trueSoft (starClockWorld i _ (restrictKeptReports p e r) Z) none i ∧
      isolatedClock i L (gatherStar p,assembledHalf _ (restrictKeptReports p e r),Z) = L := by
  obtain ⟨hsoft,hclock⟩ := actualDeletedSoftClock p e r Z i L hs
  refine ⟨hsoft,le_antisymm (firstClock_le _ _) ?_⟩
  simpa only [hu] using hclock

theorem actualMarkedRelay_unset_cover (p : WholeStar) (e : WholeClauseHalf)
    (r : ChildHistoryFamily (gatherStar (appendOpposite p e))) (Z : HalfClockLabels)
    (i : Fin 3) (L : ℕ) :
    let w := starClockWorld i _ r Z
    let c : PhysicalRootClause := some ((i,[]),true,p.1.1)
    (trueSoft w none i ∧
      isolatedClock i L (gatherStar (appendOpposite p e),assembledHalf _ r,Z) = L ∧
      actualClockHistory w (L+1) (c,0) L) →
    (trueSoft (starClockWorld i _ (restrictKeptReports p e r) Z) none i ∧
      isolatedClock i L (gatherStar p,assembledHalf _ (restrictKeptReports p e r),Z) = L) ∧
      ∃ k,helperReady w (actualClockHistory w L) L (c,0) k ∧
        trueCavityReq w (actualClockHistory w (L+1)) c k L false := by
  dsimp only
  rintro ⟨hs,hu,hf⟩
  refine ⟨actualDeletedSoftClock_unset p e r Z i L hs hu,?_⟩
  rwa [actualClockHistory_writes,actualRound_update] at hf

#print axioms rootFalseRequest_split
#print axioms actualDeletedSoftClock_unset
#print axioms actualMarkedRelay_unset_cover
end Response.SATModel.EnergyBridge
