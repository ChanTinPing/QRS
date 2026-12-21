module

public import CriticalQueryActualSlotSum
@[expose] public section

/-! Concrete signed-drive bounds along the physical retained-sample run.
The drift envelope uses only rate difference and lost neighbors; it does
not invoke the conclusion of the signed martingale approximation. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_signed_drift_from_cursor_caps
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {K : ℕ}
    (C : TrueChronology G univ S K)
    (T : CanonicalCursor V) (tr : Path (Arrival (V:=V)) K)
    (x0 : V) (u b D B M Q R : ℝ) (hb : 0≤b) (hD : 0≤D) (hB : 0≤B)
    (hM : 0≤M) (hQ : 0≤Q) (hR : 0≤R)
    (hDegree : ∀ x,degreeReal G x≤D)
    (hCode : ∀ x y,x≠y→codegreeOff G y x≤B)
    (hSample : ∀ x,((hostHits G x S).card:ℝ)≤M)
    (hSame : ∀ i : Fin K,C.state i.val=(truePathCursor G T K tr i.val).state)
    (hCaps : ∀ i : Fin K,cursorQ (truePathCursor G T K tr i.val)≤Q ∧
      |cursorQ (truePathCursor G T K tr i.val)-u|≤R) :
    ∀ i : Fin K,signedCursorDrift G (truePathCursor G T K tr i.val) u b≤
      (R*D+Q*((K:ℝ)*B+M))*b := by
  intro i
  let U := truePathCursor G T K tr i.val
  have hi := hSame i
  change C.state i.val=U.state at hi
  have hcap := hCaps i
  change signedCursorDrift G U u b≤_
  cases hCur : U.state.queue.current with
  | nil =>
    rw [signedCursorDrift,hCur]
    positivity
  | cons x xs =>
    have hInd := (canonical_host_pop_head G C U i hi x xs hCur).1
    have hx : C.parent x0 i.val=x := by simp [parent,active,hi,hCur]
    have h := true_missing_candidate_cap C (subset_univ _) x0 i.val hInd B M hCode hB
      (by rw [hx]; exact hSample x)
    rw [hx,hi] at h
    have hDiff : (((neighbors G x)\hostHits G x U.state.unseen).card:ℝ)≤(K:ℝ)*B+M := h
    rw [signedCursorDrift,hCur]
    change (|cursorQ U-u| * degreeReal G x+cursorQ U*((neighbors G x \ hostHits G x U.state.unseen).card:ℝ))*b≤_
    apply mul_le_mul_of_nonneg_right _ hb
    apply add_le_add
    · exact mul_le_mul hcap.2 (hDegree x) (by unfold degreeReal; positivity) hR
    · exact mul_le_mul hcap.1 hDiff (Nat.cast_nonneg _) hQ

#print axioms actual_signed_drift_from_cursor_caps
end
end JSP960.CriticalQuery.FixedSample
