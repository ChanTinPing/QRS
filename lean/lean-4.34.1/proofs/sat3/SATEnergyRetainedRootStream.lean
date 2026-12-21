module

public import SATEnergyActualClockRegion
@[expose] public section

/-!
# Exact retained-clause equality and monotonicity at a soft root

Each retained child's cavity sits in a common forward-closed region.
The root owner itself can lie outside that region. Its retained-clause
stream is still equal, because it reads only those child cavities and
the unchanged local hard bits. Deleting one additional stream cannot
create a new root request or move the first adoption earlier.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

theorem helperReady_retained_clause {w z : RootClockWorld} {i : Fin 3} {U : TapeAddress → Prop}
    (h : ClockRegionAgrees w z i U) {p q : ActualHistory} (hp : sameScopedHistory i U p q)
    (r : ℕ) (v : PhysicalRootVariable) (s : Bool) (n : ℕ) (hi : v.1=i)
    (hcl : rootClauseExists w.1.1 (some (v,s,n)) = rootClauseExists z.1.1 (some (v,s,n)))
    (hm : ∀ j : Fin 3,sceneHardMark w.1 (namedRootPort (some (v,s,n)) j).1 =
      sceneHardMark z.1 (namedRootPort (some (v,s,n)) j).1)
    (hu : ∀ j : Fin 3,j≠0 → U (namedRootPort (some (v,s,n)) j).1.2) (k : Fin 3) :
    helperReady w p r (some (v,s,n),0) k = helperReady z q r (some (v,s,n),0) k := by
  let c : PhysicalRootClause := some (v,s,n)
  have hmark (j : Fin 3) : sceneHardMark w.1 (namedRootPort c j).1 =
      sceneHardMark z.1 (namedRootPort c j).1 := hm j
  have hT (j : Fin 3) (hj : j ≠ 0) : trueTie w c j = trueTie z c j := by
    funext r
    unfold trueTie
    rw [h.rows _ ((namedRootPort_same_half v s n j).trans hi) (hu j hj)]
  have hF (j : Fin 3) (hj : j ≠ 0) : trueFallback w c j = trueFallback z c j := by
    unfold trueFallback
    rw [h.fallback _ ((namedRootPort_same_half v s n j).trans hi) (hu j hj)]
  have hQ (j : Fin 3) (hj : j ≠ 0) : trueCavityReq w p c j = trueCavityReq z q c j := by
    have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
    exact trueCavityReq_agrees_scoped h hp (c,j) ((namedRootPort_same_half v s n j).trans hi) (hu j hj)
      (namedRootPort_parent_of_child v s n j hjv)
  change helperReady w p r (c,0) k = helperReady z q r (c,0) k
  have hn : trueNoHard w c = trueNoHard z c := by
    unfold trueNoHard
    simp only [hmark]
  have hs (j : Fin 3) : trueSoft w c j = trueSoft z c j := congrArg (· = none) (hmark j)
  by_cases hk : k=0
  · simp [helperReady,hk]
  have hOld : (∀ l,l ≠ k → l ≠ 0 → trueSoft w c l →
        firstClock r (trueCavityReq w p c l) < r ∧
          clockBit r (trueCavityReq w p c l) (trueTie w c l) (trueFallback w c l) = false) =
      (∀ l,l ≠ k → l ≠ 0 → trueSoft z c l →
        firstClock r (trueCavityReq z q c l) < r ∧
          clockBit r (trueCavityReq z q c l) (trueTie z c l) (trueFallback z c l) = false) := by
    apply propext
    constructor
    · intro hh l hl hj hsoft
      rw [← hQ l hj,← hT l hj,← hF l hj]
      exact hh l hl hj ((hs l).symm ▸ hsoft)
    · intro hh l hl hj hsoft
      rw [hQ l hj,hT l hj,hF l hj]
      exact hh l hl hj (hs l ▸ hsoft)
  unfold helperReady
  change (rootClauseExists w.1.1 c ∧ _)= (rootClauseExists z.1.1 c ∧ _)
  rw [hOld]
  simp only [show rootClauseExists w.1.1 c = rootClauseExists z.1.1 c from hcl,
    hn,hs,hQ k hk]


theorem retainedClause_clockStream {w z : RootClockWorld} {i : Fin 3} {U : TapeAddress → Prop}
    (closed : ∀ a c,U a → U (a++[c])) (h : ClockRegionAgrees w z i U)
    (v : PhysicalRootVariable) (s : Bool) (n : ℕ) (hi : v.1=i)
    (hcl : rootClauseExists w.1.1 (some (v,s,n)) = rootClauseExists z.1.1 (some (v,s,n)))
    (hm : ∀ j : Fin 3,sceneHardMark w.1 (namedRootPort (some (v,s,n)) j).1 =
      sceneHardMark z.1 (namedRootPort (some (v,s,n)) j).1)
    (hu : ∀ j : Fin 3,j≠0 → U (namedRootPort (some (v,s,n)) j).1.2)
    (L r : ℕ) (hr : r<L) :
    actualClockHistory w L (some (v,s,n),0) r = actualClockHistory z L (some (v,s,n),0) r := by
  let c : PhysicalRootClause := some (v,s,n)
  let A := actualClockHistory w r
  let B := actualClockHistory z r
  have hx (u : RootClockWorld) :
      actualClockHistory u L (c,0) r = trueRound u (actualClockHistory u r) r (c,0) := by
    rw [← actualClockHistory_writes]
    exact actualClockHistory_frozen u (r+1) L (Nat.succ_le_of_lt hr) _ _ (Nat.lt_succ_self r)
  rw [hx w,hx z]
  apply propext
  rw [actualRound_update,actualRound_update]
  have hR (k : Fin 3) : helperReady w A r (c,0) k = helperReady z B r (c,0) k :=
    helperReady_retained_clause h (actualClockHistory_on_region closed h r) r v s n hi hcl hm hu k
  have hQ (k : Fin 3) (hk : k≠0) :
      trueCavityReq w (actualClockHistory w (r+1)) c k =
        trueCavityReq z (actualClockHistory z (r+1)) c k := by
    have hk' : k.val≠0 := fun hx => hk (Fin.ext hx)
    exact trueCavityReq_agrees_scoped h (actualClockHistory_on_region closed h (r+1))
      (c,k) ((namedRootPort_same_half v s n k).trans hi) (hu k hk)
      (namedRootPort_parent_of_child v s n k hk')
  change (∃ k,helperReady w A r (c,0) k ∧ trueCavityReq w (actualClockHistory w (r+1)) c k r false) ↔
    (∃ k,helperReady z B r (c,0) k ∧ trueCavityReq z (actualClockHistory z (r+1)) c k r false)
  constructor
  · rintro ⟨k,hk,hf⟩
    have hne : k≠0 := hk.2.2.2.1
    exact ⟨k,hR k ▸ hk,by rwa [← hQ k hne]⟩
  · rintro ⟨k,hk,hf⟩
    have hne : k≠0 := hk.2.2.2.1
    exact ⟨k,(hR k).symm ▸ hk,by rwa [hQ k hne]⟩

theorem absentClause_clockStream (w : RootClockWorld) (c : PhysicalRootClause) (j : Fin 3)
    (h : ¬rootClauseExists w.1.1 c) (L r : ℕ) :
    ¬actualClockHistory w L (c,j) r := by
  by_cases hr : r<L
  · rw [actualClockHistory_frozen w (r+1) L (Nat.succ_le_of_lt hr) _ _ (Nat.lt_succ_self r),
      actualClockHistory_writes,actualRound_update]
    exact fun ⟨_,hk,_⟩ => h hk.1
  · exact actualClockHistory_late w L _ r (le_of_not_gt hr)

theorem rootRequests_mono_of_retained {w z : RootClockWorld} {i : Fin 3}
    (hrow : z.2.1 (i,[]) = w.2.1 (i,[]))
    (hk : ∀ s n,rootClauseExists z.1.1 (some ((i,[]),s,n)) → ∀ L r,r<L →
      actualClockHistory z L (some ((i,[]),s,n),0) r =
      actualClockHistory w L (some ((i,[]),s,n),0) r)
    (L r : ℕ) (hr : r<L) (b : Bool) :
    trueCavityReq z (actualClockHistory z L) none i r b →
      trueCavityReq w (actualClockHistory w L) none i r b := by
  intro h
  rcases h with h|⟨e,he,hf⟩
  · apply Or.inl
    unfold trueProposal at h ⊢
    simpa only [namedRootPort,hrow] using h
  · have hparent : namedParentClause (namedRootPort none i).1 = none := rfl
    obtain ⟨v,s,n,hcl,hvi,hj⟩ := makesValue_from_up e (none,i) b hparent he
    have hv1 : (namedRootPort e.1 e.2).1 = (i,[]) := he.2.1
    have he0 : e.2=0 := Fin.ext hj
    rw [hcl,he0] at hv1
    have hv : v=(i,[]) := by simpa only [namedRootPort,Fin.val_zero,ite_true] using hv1
    subst v
    have heq : e = (some ((i,[]),s,n),0) := Prod.ext hcl he0
    have hex : rootClauseExists z.1.1 (some ((i,[]),s,n)) := by
      by_contra hc
      exact absentClause_clockStream z _ 0 hc L r (heq ▸ hf)
    exact Or.inr ⟨e,he,heq.symm ▸ (hk s n hex L r hr ▸ (heq ▸ hf))⟩

theorem rootClock_mono_of_retained {w z : RootClockWorld} {i : Fin 3}
    (hrow : z.2.1 (i,[]) = w.2.1 (i,[]))
    (hk : ∀ s n,rootClauseExists z.1.1 (some ((i,[]),s,n)) → ∀ L r,r<L →
      actualClockHistory z L (some ((i,[]),s,n),0) r =
      actualClockHistory w L (some ((i,[]),s,n),0) r) (L : ℕ) :
    firstClock L (trueCavityReq w (actualClockHistory w L) none i) ≤
      firstClock L (trueCavityReq z (actualClockHistory z L) none i) := by
  let q := trueCavityReq z (actualClockHistory z L) none i
  let p := trueCavityReq w (actualClockHistory w L) none i
  by_cases h : firstClock L q < L
  · have hr := firstClock_requests h
    exact firstClock_le_round h (hr.elim (fun hl => Or.inl
      (rootRequests_mono_of_retained hrow hk L (firstClock L q) h false hl))
      (fun hh => Or.inr (rootRequests_mono_of_retained hrow hk L (firstClock L q) h true hh)))
  · have hz : firstClock L q=L := le_antisymm (firstClock_le L q) (le_of_not_gt h)
    change firstClock L p ≤ firstClock L q
    rw [hz]
    exact firstClock_le L p

#print axioms retainedClause_clockStream
#print axioms rootClock_mono_of_retained
end Response.SATModel.EnergyBridge
