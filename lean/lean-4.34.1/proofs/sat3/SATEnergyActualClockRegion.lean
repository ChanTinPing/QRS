module

public import SATEnergyActualClockHalfLocality
@[expose] public section

/-!
# Exact cavity clocks on a forward-closed region of one actual half

Deleting the root's one occurrence changes an ancestor but not any
retained child subtree. Port histories owned strictly in those subtrees
can be compared without requiring equality of the two entire halves.
The current least closure is still used, not an independent reset.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

structure ClockRegionAgrees (w z : RootClockWorld) (i : Fin 3) (U : TapeAddress → Prop) : Prop where
  marks : ∀ v : PhysicalRootVariable,v.1=i → U v.2 → sceneHardMark w.1 v = sceneHardMark z.1 v
  clauses : ∀ (v : PhysicalRootVariable) s k,v.1=i → U v.2 →
    rootClauseExists w.1.1 (some (v,s,k)) = rootClauseExists z.1.1 (some (v,s,k))
  rows : ∀ v : PhysicalRootVariable,v.1=i → U v.2 → w.2.1 v = z.2.1 v
  fallback : ∀ v : PhysicalRootVariable,v.1=i → U v.2 → w.2.2 v = z.2.2 v

def isScopedUpward (i : Fin 3) (U : TapeAddress → Prop) (e : ActualRootPort) : Prop :=
  isUpwardPort i e ∧ U (namedRootPort e.1 e.2).1.2

def sameScopedHistory (i : Fin 3) (U : TapeAddress → Prop) (p q : ActualHistory) : Prop :=
  ∀ e,isScopedUpward i U e → ∀ t,p e t = q e t

theorem named_scope_closed {U : TapeAddress → Prop} (closed : ∀ a c,U a → U (a++[c]))
    (v : PhysicalRootVariable) (s : Bool) (j : ℕ) (hv : U v.2) (k : Fin 3) :
    U (namedRootPort (some (v,s,j)) k).1.2 := by
  by_cases h : k.val=0
  · simpa only [namedRootPort,h,ite_true] using hv
  · simpa only [namedRootPort,h,ite_false] using closed v.2 (s,j,decide (k.val=2)) hv

theorem scopedFollow_closed {U : TapeAddress → Prop} (closed : ∀ a c,U a → U (a++[c]))
    (w : RootClockWorld) (p : ActualHistory) (r : ℕ) (i : Fin 3)
    {src dst : ActualRootPort} (hd : isScopedUpward i U dst) (h : trueRoundFollow w p r src dst) :
    isScopedUpward i U src := by
  refine ⟨upwardFollow_closed w p r i hd.1 h,?_⟩
  obtain ⟨⟨v,s,j,he,_,h0⟩,hU⟩ := hd
  obtain ⟨k,_,hm⟩ := h
  rw [hm.2.1,he]
  have hv : U v.2 := by
    rw [he,show dst.2=0 from Fin.ext h0] at hU
    simpa only [namedRootPort,Fin.val_zero,ite_true] using hU
  exact named_scope_closed closed v s j hv k

theorem trueCavityReq_agrees_scoped {w z : RootClockWorld} {i : Fin 3} {U : TapeAddress → Prop}
    (h : ClockRegionAgrees w z i U) {p q : ActualHistory} (hp : sameScopedHistory i U p q)
    (e : ActualRootPort) (he : (namedRootPort e.1 e.2).1.1 = i)
    (hu : U (namedRootPort e.1 e.2).1.2)
    (hparent : namedParentClause (namedRootPort e.1 e.2).1 = e.1) :
    trueCavityReq w p e.1 e.2 = trueCavityReq z q e.1 e.2 := by
  funext t b
  have hrows := congrFun (h.rows _ he hu) t
  have hsrc (f : ActualRootPort) (hf : makesValue f e b) : p f t = q f t :=
    hp f ⟨he ▸ makesValue_from_up f e b hparent hf,hf.2.1.symm ▸ hu⟩ t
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

theorem helperReady_agrees_scoped {w z : RootClockWorld} {i : Fin 3} {U : TapeAddress → Prop} (closed : ∀ a c,U a → U (a++[c]))
    (h : ClockRegionAgrees w z i U) {p q : ActualHistory} (hp : sameScopedHistory i U p q)
    (r : ℕ) (e : ActualRootPort) (he : isScopedUpward i U e) (k : Fin 3) :
    helperReady w p r e k = helperReady z q r e k := by
  rcases e with ⟨c,j⟩
  obtain ⟨⟨v,s,n,hc,hi,hj⟩,hU⟩ := he
  change c = some (v,s,n) at hc
  subst c
  have hj0 : j = 0 := Fin.ext hj
  subst j
  let c : PhysicalRootClause := some (v,s,n)
  have hv : U v.2 := by simpa only [namedRootPort,Fin.val_zero,ite_true] using hU
  have hu (j : Fin 3) : U (namedRootPort c j).1.2 := named_scope_closed closed v s n hv j
  have hm (j : Fin 3) : sceneHardMark w.1 (namedRootPort c j).1 =
      sceneHardMark z.1 (namedRootPort c j).1 :=
    h.marks _ ((namedRootPort_same_half v s n j).trans hi) (hu j)
  have hT (j : Fin 3) : trueTie w c j = trueTie z c j := by
    funext r
    unfold trueTie
    rw [h.rows _ ((namedRootPort_same_half v s n j).trans hi) (hu j)]
  have hF (j : Fin 3) : trueFallback w c j = trueFallback z c j := by
    unfold trueFallback
    rw [h.fallback _ ((namedRootPort_same_half v s n j).trans hi) (hu j)]
  have hQ (j : Fin 3) (hj : j ≠ 0) : trueCavityReq w p c j = trueCavityReq z q c j := by
    have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
    exact trueCavityReq_agrees_scoped h hp (c,j) ((namedRootPort_same_half v s n j).trans hi) (hu j)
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
  simp only [show rootClauseExists w.1.1 c = rootClauseExists z.1.1 c from h.clauses v s n hi hv,
    hn,hs,hQ k hk]

theorem trueRound_on_region_agrees {w z : RootClockWorld} {i : Fin 3} {U : TapeAddress → Prop} (closed : ∀ a c,U a → U (a++[c]))
    (h : ClockRegionAgrees w z i U) {p q : ActualHistory} (hp : sameScopedHistory i U p q)
    (r : ℕ) (e : ActualRootPort) (he : isScopedUpward i U e) :
    trueRound w p r e = trueRound z q r e := by
  apply propext
  refine leastRound_on_closed_ports (isScopedUpward i U) _ _ _ _
    (fun _ _ => scopedFollow_closed closed w p r i) (fun _ _ => scopedFollow_closed closed z q r i) ?_ ?_ e he
  · intro dst hd
    have hport (k : Fin 3) : (namedRootPort dst.1 k).1.1 = i := by
      obtain ⟨v,s,j,hc,hi,_⟩ := hd.1
      rw [hc,namedRootPort_same_half,hi]
    have hU (k : Fin 3) : U (namedRootPort dst.1 k).1.2 := by
      obtain ⟨⟨v,s,j,hc,_,hj⟩,hv⟩ := hd
      rw [hc] at hv ⊢
      have he : U v.2 := by
        have hd0 : dst.2=0 := Fin.ext hj
        simpa only [hd0,namedRootPort,Fin.val_zero,ite_true] using hv
      exact named_scope_closed closed v s j he k
    have hP (k : Fin 3) : trueProposal w (namedRootPort dst.1 k).1 r (frameBit (namedRootPort dst.1 k).2 false) =
        trueProposal z (namedRootPort dst.1 k).1 r (frameBit (namedRootPort dst.1 k).2 false) := by
      unfold trueProposal
      rw [h.rows _ (hport k) (hU k)]
    unfold trueRoundSeed
    simp only [helperReady_agrees_scoped closed h hp r dst hd,hP]
  · intro src dst _ hd
    unfold trueRoundFollow
    simp only [helperReady_agrees_scoped closed h hp r dst hd]

theorem actualClockHistory_on_region {w z : RootClockWorld} {i : Fin 3} {U : TapeAddress → Prop} (closed : ∀ a c,U a → U (a++[c]))
    (h : ClockRegionAgrees w z i U) (L : ℕ) :
    sameScopedHistory i U (actualClockHistory w L) (actualClockHistory z L) := by
  induction L with
  | zero => exact fun _ _ _ => rfl
  | succ L ih =>
    intro e he t
    by_cases ht : t=L
    · subst t
      rw [actualClockHistory_writes,actualClockHistory_writes]
      exact trueRound_on_region_agrees closed h ih L e he
    · rw [actualClockHistory_preserves _ _ _ ht,actualClockHistory_preserves _ _ _ ht]
      exact ih e he t


#print axioms scopedFollow_closed
#print axioms actualClockHistory_on_region
end Response.SATModel.EnergyBridge
