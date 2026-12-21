module

public import SATEnergyActualUpwardCut
@[expose] public section

/-!
# Exact cavity clock locality on one physical half

Worlds agreeing only on one marked half, its incoming hard bit, and its
own labels have exactly the same final cavity request there. This uses
the closed upward cut at every time, not absence of a short loop or
a claim that the whole marked root graph is independent across halves.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

structure ClockHalfAgrees (w z : RootClockWorld) (i : Fin 3) : Prop where
  marks : ∀ v : PhysicalRootVariable,v.1=i → sceneHardMark w.1 v = sceneHardMark z.1 v
  clauses : ∀ (v : PhysicalRootVariable) s k,v.1=i →
    rootClauseExists w.1.1 (some (v,s,k)) = rootClauseExists z.1.1 (some (v,s,k))
  rows : ∀ v : PhysicalRootVariable,v.1=i → w.2.1 v = z.2.1 v
  fallback : ∀ v : PhysicalRootVariable,v.1=i → w.2.2 v = z.2.2 v

def sameUpHistory (i : Fin 3) (p q : ActualHistory) : Prop :=
  ∀ e,isUpwardPort i e → ∀ t,p e t = q e t

theorem trueCavityReq_agrees {w z : RootClockWorld} {i : Fin 3}
    (h : ClockHalfAgrees w z i) {p q : ActualHistory} (hp : sameUpHistory i p q)
    (e : ActualRootPort) (he : (namedRootPort e.1 e.2).1.1 = i)
    (hparent : namedParentClause (namedRootPort e.1 e.2).1 = e.1) :
    trueCavityReq w p e.1 e.2 = trueCavityReq z q e.1 e.2 := by
  funext t b
  have hrows := congrFun (h.rows _ he) t
  have hsrc (f : ActualRootPort) (hf : makesValue f e b) : p f t = q f t :=
    hp f (he ▸ makesValue_from_up f e b hparent hf) t
  unfold trueCavityReq trueProposal
  rw [hrows]
  apply propext
  constructor
  · rintro (h|⟨f,hf,hz⟩)
    · exact Or.inl h
    · exact Or.inr ⟨f,hf,hsrc f hf ▸ hz⟩
  · rintro (h|⟨f,hf,hz⟩)
    · exact Or.inl h
    · exact Or.inr ⟨f,hf,(hsrc f hf).symm ▸ hz⟩

theorem helperReady_agrees {w z : RootClockWorld} {i : Fin 3}
    (h : ClockHalfAgrees w z i) {p q : ActualHistory} (hp : sameUpHistory i p q)
    (r : ℕ) (e : ActualRootPort) (he : isUpwardPort i e) (k : Fin 3) :
    helperReady w p r e k = helperReady z q r e k := by
  rcases e with ⟨c,j⟩
  obtain ⟨v,s,n,hc,hi,hj⟩ := he
  change c = some (v,s,n) at hc
  subst c
  have hj0 : j = 0 := Fin.ext hj
  subst j
  let c : PhysicalRootClause := some (v,s,n)
  have hm (j : Fin 3) : sceneHardMark w.1 (namedRootPort c j).1 =
      sceneHardMark z.1 (namedRootPort c j).1 :=
    h.marks _ ((namedRootPort_same_half v s n j).trans hi)
  have hT (j : Fin 3) : trueTie w c j = trueTie z c j := by
    funext r
    unfold trueTie
    rw [h.rows _ ((namedRootPort_same_half v s n j).trans hi)]
  have hF (j : Fin 3) : trueFallback w c j = trueFallback z c j := by
    unfold trueFallback
    rw [h.fallback _ ((namedRootPort_same_half v s n j).trans hi)]
  have hQ (j : Fin 3) (hj : j ≠ 0) : trueCavityReq w p c j = trueCavityReq z q c j := by
    have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
    exact trueCavityReq_agrees h hp (c,j) ((namedRootPort_same_half v s n j).trans hi)
      (namedRootPort_parent_of_child v s n j hjv)
  change helperReady w p r (c,0) k = helperReady z q r (c,0) k
  have hn : trueNoHard w c = trueNoHard z c := by
    unfold trueNoHard
    simp only [hm]
  have hs (j : Fin 3) : trueSoft w c j = trueSoft z c j := congrArg (· = none) (hm j)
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
      rw [← hQ l hj,← hT,← hF]
      exact hh l hl hj ((hs l).symm ▸ hsoft)
    · intro hh l hl hj hsoft
      rw [hQ l hj,hT,hF]
      exact hh l hl hj (hs l ▸ hsoft)
  unfold helperReady
  change (rootClauseExists w.1.1 c ∧ _)= (rootClauseExists z.1.1 c ∧ _)
  rw [hOld]
  simp only [show rootClauseExists w.1.1 c = rootClauseExists z.1.1 c from h.clauses v s n hi,
    hn,hs,hQ k hk]

theorem trueRound_on_half_agrees {w z : RootClockWorld} {i : Fin 3}
    (h : ClockHalfAgrees w z i) {p q : ActualHistory} (hp : sameUpHistory i p q)
    (r : ℕ) (e : ActualRootPort) (he : isUpwardPort i e) :
    trueRound w p r e = trueRound z q r e := by
  apply propext
  refine leastRound_on_closed_ports (isUpwardPort i) _ _ _ _
    (fun _ _ => upwardFollow_closed w p r i) (fun _ _ => upwardFollow_closed z q r i) ?_ ?_ e he
  · intro dst hd
    have hport (k : Fin 3) : (namedRootPort dst.1 k).1.1 = i := by
      obtain ⟨v,s,j,hc,hi,_⟩ := hd
      rw [hc,namedRootPort_same_half,hi]
    have hP (k : Fin 3) : trueProposal w (namedRootPort dst.1 k).1 r (frameBit (namedRootPort dst.1 k).2 false) =
        trueProposal z (namedRootPort dst.1 k).1 r (frameBit (namedRootPort dst.1 k).2 false) := by
      unfold trueProposal
      rw [h.rows _ (hport k)]
    unfold trueRoundSeed
    simp only [helperReady_agrees h hp r dst hd,hP]
  · intro src dst _ hd
    unfold trueRoundFollow
    simp only [helperReady_agrees h hp r dst hd]

theorem actualClockHistory_on_half {w z : RootClockWorld} {i : Fin 3}
    (h : ClockHalfAgrees w z i) (L : ℕ) :
    sameUpHistory i (actualClockHistory w L) (actualClockHistory z L) := by
  induction L with
  | zero => exact fun _ _ _ => rfl
  | succ L ih =>
    intro e he t
    by_cases ht : t=L
    · subst t
      rw [actualClockHistory_writes,actualClockHistory_writes]
      exact trueRound_on_half_agrees h ih L e he
    · rw [actualClockHistory_preserves _ _ _ ht,actualClockHistory_preserves _ _ _ ht]
      exact ih e he t

theorem actualRootCavity_on_half {w z : RootClockWorld} {i : Fin 3}
    (h : ClockHalfAgrees w z i) (L : ℕ) :
    trueCavityReq w (actualClockHistory w L) none i =
      trueCavityReq z (actualClockHistory z L) none i :=
  trueCavityReq_agrees h (actualClockHistory_on_half h L) (none,i) rfl rfl

theorem ClockHalfAgrees_of_own_data {w z : RootClockWorld} {i : Fin 3}
    (hbare : tripleBareAt w.1.1 i = tripleBareAt z.1.1 i)
    (hmarks : tripleMarkAt w.1.2 i = tripleMarkAt z.1.2 i)
    (hroot : rootReceives w.1.2 i = rootReceives z.1.2 i)
    (hRows : ∀ v : PhysicalRootVariable,v.1=i → w.2.1 v = z.2.1 v)
    (hFallback : ∀ v : PhysicalRootVariable,v.1=i → w.2.2 v = z.2.2 v) :
    ClockHalfAgrees w z i := by
  refine ⟨?_,?_,hRows,hFallback⟩
  · rintro ⟨j,a⟩ h
    have he : j=i := h
    subst j
    unfold sceneHardMark sceneIncoming
    simp only [hmarks,hroot]
  · rintro ⟨j,a⟩ s k h
    have he : j=i := h
    subst j
    unfold rootClauseExists rootChildCount rootVariableExists
    simp only [hbare]

#print axioms helperReady_agrees
#print axioms actualRootCavity_on_half
#print axioms ClockHalfAgrees_of_own_data
end Response.SATModel.EnergyBridge