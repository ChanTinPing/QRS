module

public import CriticalQueryActualVisibleTotalBill
public import CriticalQueryActualTotalSquare
@[expose] public section

/-! The squared total-offspring error in the concrete visible TV is
the decomposition for the genuine fixed-size sample, with the unseen
quota equal to the visible number of undiscovered retained vertices. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FIFO FixedSample TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem true_canonical_visible_mean_split (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {K r : ℕ} (C : TrueChronology G univ S K)
    (U : CanonicalCursor V) (i : Fin K) (hSame : C.state i.val=U.state)
    (hQuota : U.quota=(S∩U.state.unseen).card) (hSize : S.card=r) (x : V) (old : List V)
    (hX : U.state.queue.current=x::old)
    (D : ℝ) (hN : 0<Fintype.card V) (hPop : 0<U.state.unseen.card) :
    let N := (Fintype.card V:ℝ)
    let q := cursorQ U
    let j := ((C.state i.val).processed.card:ℝ)
    let E := (trueExposed C i.val:ℝ)
    visibleRowMeanSquare G r (D/N) U≤
      5*((q*(degreeReal G x-D))^2 +
        (q*((ordinaryRawCode C x i.val:ℝ)-(D^2/N)*j))^2+
        actualCursorOldSquare G univ U+
        (q*(newlyForcedLoss C x i.val:ℝ))^2+
        ((((U.quota:ℝ)*D/N)*((E-D*j)/(N-E))))^2) := by
  dsimp only
  obtain ⟨hi,hParent⟩ := canonical_host_pop_head G C U i hSame x old hX
  have hm : U.quota=r-(knownRetained U.state).card := by
    have he := C.true_retained_quota_count (subset_univ _) i.val i.isLt.le
    rwa [hSame,hSize,←hQuota] at he
  have hNat : 0<(univ : Finset V).card := by rwa [card_univ]
  have hS := actual_total_rate_square C x i.val hi D (U.quota:ℝ) hNat (hSame ▸ hPop)
  dsimp only at hS
  rw [card_univ] at hS
  have hPopE : actualTotalCandidates C x i.val=(hostHits G x U.state.unseen).card := by
    simp only [actualTotalCandidates,hParent,hSame]
  have hRow : (hostRowCount C x i.val:ℝ)=degreeReal G x := by
    simp only [hostRowCount,hParent,degreeReal,neighbors]
  have hOld : (cursorQ U*(C.oldCount x i.val:ℝ))^2=actualCursorOldSquare G univ U := by
    simp only [oldCount,hSame,hParent,actualCursorOldSquare,hX]
  rw [hPopE,hRow,hSame] at hS
  change (cursorQ U*((hostHits G x U.state.unseen).card:ℝ)-(U.quota:ℝ)*D/(Fintype.card V:ℝ))^2≤_ at hS
  unfold cursorQ at hOld
  rw [hOld] at hS
  rw [visibleRowMeanSquare,hX,←hm,hSame]
  convert hS using 1
  all_goals unfold cursorQ; ring

#print axioms true_canonical_visible_mean_split
end
end JSP960.CriticalQuery.Predictable
