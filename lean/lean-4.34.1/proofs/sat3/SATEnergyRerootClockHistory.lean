module

public import SATEnergyRerootPorts
@[expose] public section

/-!
# The same synchronous least histories after a genuine physical re-root

Forward-closed owner regions and their exact address renaming commute
with each least current closure and then with the induction in time.
No fresh randomness or unconditional replacement for the child reports
appears in the comparison.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

theorem rerootNamedProposal (w : RootClockWorld) (i : Fin 3) (a : HalfAddress)
    (l : TapeAddress) (s : Bool) (n : ℕ) (j : Fin 3) (r : ℕ) (b : Bool) :
    trueProposal (rerootChildWorld w i a) (namedRootPort (some ((i,l),s,n)) j).1 r
      (frameBit (namedRootPort (some ((i,l),s,n)) j).2 b) =
    trueProposal w (namedRootPort (some ((i,a::l),s,n)) j).1 r
      (frameBit (namedRootPort (some ((i,a::l),s,n)) j).2 b) := by
  let c : PhysicalRootClause := some ((i,l),s,n)
  let cl : PhysicalRootClause := prefixRootClause a c
  change trueProposal _ (namedRootPort c j).1 _ _ = trueProposal _ (namedRootPort cl j).1 _ _
  have hprefix := prefixNamedPort a (i,l) s n j
  have hi : (namedRootPort c j).1.1=i := namedRootPort_same_half _ _ _ _
  have hvar : (namedRootPort c j).1 = (i,(namedRootPort c j).1.2) := Prod.ext hi rfl
  have hpref : namedRootPort cl j = ((i,a::(namedRootPort c j).1.2),(namedRootPort c j).2) := by
    change namedRootPort (prefixRootClause a c) j = _
    rw [show namedRootPort (prefixRootClause a c) j = _ from hprefix,hi]
  unfold trueProposal
  simp only [hpref]
  conv_lhs => rw [hvar,rerootChild_rows]
  have hs : (namedRootPort cl j).2 = (namedRootPort c j).2 := by rw [hpref]
  rw [show (namedRootPort (some ((i,a::l),s,n)) j).2 = (namedRootPort c j).2 from hs]

theorem rerootHelperReady (w : RootClockWorld) (i : Fin 3) (a : HalfAddress)
    (hb : bareFromHistory (tripleMarkAt w.1.2 i) = tripleBareAt w.1.1 i)
    (hi : ¬sceneIncoming w.1 (i,[a])) (ha : a.2.1 < (actualArm (tripleBareAt w.1.1 i) a.1).1)
    {p q : ActualHistory} (h : shiftedUpHistory a i p q) (r : ℕ) {e : ActualRootPort}
    (he : isUpwardPort i e) (k : Fin 3) :
    helperReady (rerootChildWorld w i a) p r e k = helperReady w q r (prefixRootPort a e) k := by
  rcases e with ⟨ec,j⟩
  obtain ⟨⟨v,l⟩,s,n,hc,hid,h0⟩ := he
  change v=i at hid
  subst v
  change ec=some ((i,l),s,n) at hc
  subst ec
  have hj : j=0 := Fin.ext h0
  subst j
  let z := rerootChildWorld w i a
  let c : PhysicalRootClause := some ((i,l),s,n)
  let cl : PhysicalRootClause := prefixRootClause a c
  have hpI (j : Fin 3) : (namedRootPort c j).1.1=i := namedRootPort_same_half _ _ _ _
  have hprefix (j : Fin 3) : namedRootPort cl j = ((i,a::(namedRootPort c j).1.2),(namedRootPort c j).2) := by
    change namedRootPort (prefixRootClause a c) j = _
    rw [show namedRootPort (prefixRootClause a c) j = _ from prefixNamedPort a (i,l) s n j,hpI j]
  have hvar (j : Fin 3) : (namedRootPort c j).1 = (i,(namedRootPort c j).1.2) :=
    Prod.ext (namedRootPort_same_half _ _ _ _) rfl
  have hm (j : Fin 3) : sceneHardMark z.1 (namedRootPort c j).1 = sceneHardMark w.1 (namedRootPort cl j).1 := by
    simp only [hprefix]
    conv_lhs => rw [hvar]
    exact rerootChild_hardMark w i a _ hb hi
  have hsign (j : Fin 3) : (namedRootPort c j).2 = (namedRootPort cl j).2 := by rw [hprefix]
  have hT (j : Fin 3) : trueTie z c j = trueTie w cl j := by
    funext t
    unfold trueTie
    simp only [hprefix]
    conv_lhs => rw [hvar,rerootChild_rows]
  have hB (j : Fin 3) : trueFallback z c j = trueFallback w cl j := by
    unfold trueFallback
    simp only [hprefix]
    conv_lhs => rw [hvar,rerootChild_fallback]
  have hQ (j : Fin 3) (hj : j≠0) : trueCavityReq z p c j = trueCavityReq w q cl j :=
    rerootCavity_internal w i a l s n j (fun h => hj (Fin.ext h)) h
  have hE : rootClauseExists z.1.1 c = rootClauseExists w.1.1 cl :=
    rerootChild_clauseExists w i a l ha s n
  have hN : trueNoHard z c = trueNoHard w cl := by
    unfold trueNoHard
    simp only [hm,hsign]
  have hS (j : Fin 3) : trueSoft z c j = trueSoft w cl j :=
    congrArg (· = none) (hm j)
  change helperReady z p r (c,0) k = helperReady w q r (cl,0) k
  by_cases hk : k=0
  · simp [helperReady,hk]
  have hOld : (∀ j,j ≠ k → j ≠ 0 → trueSoft z c j →
        firstClock r (trueCavityReq z p c j) < r ∧
          clockBit r (trueCavityReq z p c j) (trueTie z c j) (trueFallback z c j) = false) =
      (∀ j,j ≠ k → j ≠ 0 → trueSoft w cl j →
        firstClock r (trueCavityReq w q cl j) < r ∧
          clockBit r (trueCavityReq w q cl j) (trueTie w cl j) (trueFallback w cl j) = false) := by
    apply propext
    constructor
    · intro hh j hj hl hsoft
      rw [← hQ j hl,← hT,← hB]
      exact hh j hj hl ((hS j).symm ▸ hsoft)
    · intro hh j hj hl hsoft
      rw [hQ j hl,hT,hB]
      exact hh j hj hl (hS j ▸ hsoft)
  unfold helperReady
  change (rootClauseExists z.1.1 c ∧ _) = (rootClauseExists w.1.1 cl ∧ _)
  rw [hOld]
  simp only [hE,hN,hS,hQ k hk]

theorem rerootCurrentRound (w : RootClockWorld) (i : Fin 3) (a : HalfAddress)
    (hb : bareFromHistory (tripleMarkAt w.1.2 i) = tripleBareAt w.1.1 i)
    (hi : ¬sceneIncoming w.1 (i,[a])) (ha : a.2.1 < (actualArm (tripleBareAt w.1.1 i) a.1).1)
    {p q : ActualHistory} (h : shiftedUpHistory a i p q) (r : ℕ) {e : ActualRootPort}
    (he : isUpwardPort i e) :
    trueRound (rerootChildWorld w i a) p r e = trueRound w q r (prefixRootPort a e) := by
  let z := rerootChildWorld w i a
  have hready {f : ActualRootPort} (hf : isUpwardPort i f) (k : Fin 3) := rerootHelperReady w i a hb hi ha h r hf k
  apply propext
  refine leastRound_on_scoped_rename (isUpwardPort i) (isScopedUpward i (InNamedBranch a))
    (trueRoundSeed z p r) (trueRoundSeed w q r) (trueRoundFollow z p r) (trueRoundFollow w q r)
    (prefixRootPort a) (fun _ _ => upwardFollow_closed z p r i)
    (fun _ _ => scopedFollow_closed (inNamedBranch_closed a) w q r i)
    (fun _ => prefixUpward a i) (fun _ => prefixUpward_surj a i) ?_ ?_ e he
  · intro e he
    rcases e with ⟨ec,j⟩
    have he' := he
    obtain ⟨⟨v,l⟩,s,n,hc,hid,_⟩ := he'
    change v=i at hid
    subst v
    change ec=some ((i,l),s,n) at hc
    subst ec
    unfold z trueRoundSeed
    simp_rw [hready he,rerootNamedProposal w i a l s n]
    rfl
  · intro e d he hd
    rcases e with ⟨ec,j⟩
    rcases d with ⟨dc,k⟩
    obtain ⟨v,s,n,hc,_,_⟩ := he
    have hd' := hd
    obtain ⟨u,t,m,hdc,_,_⟩ := hd'
    change ec=some (v,s,n) at hc
    change dc=some (u,t,m) at hdc
    subst ec; subst dc
    unfold z trueRoundFollow
    simp_rw [hready hd,prefixMakesValue a v u s t n m j]
    rfl

theorem rerootClockHistory (w : RootClockWorld) (i : Fin 3) (a : HalfAddress)
    (hb : bareFromHistory (tripleMarkAt w.1.2 i) = tripleBareAt w.1.1 i)
    (hi : ¬sceneIncoming w.1 (i,[a])) (ha : a.2.1 < (actualArm (tripleBareAt w.1.1 i) a.1).1) (L : ℕ) :
    shiftedUpHistory a i (actualClockHistory (rerootChildWorld w i a) L) (actualClockHistory w L) := by
  induction L with
  | zero => exact fun _ _ _ => rfl
  | succ L ih =>
    intro e he t
    by_cases ht : t=L
    · subst t
      rw [actualClockHistory_writes,actualClockHistory_writes]
      exact rerootCurrentRound w i a hb hi ha ih L he
    · rw [actualClockHistory_preserves _ _ _ ht,actualClockHistory_preserves _ _ _ ht]
      exact ih e he t

#print axioms rerootHelperReady
#print axioms rerootClockHistory
end Response.SATModel.EnergyBridge
