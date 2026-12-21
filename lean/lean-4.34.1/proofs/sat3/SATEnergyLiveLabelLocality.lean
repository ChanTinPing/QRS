module

public import SATEnergyActualRelayCover
@[expose] public section

/-!
# Removing unused names before taking independent clock-label products

A clock can only use labels of genuine variables. This is proved for
the countable least closure, including support paths of any finite
length. Consequently off-path vacancy does not read labels of either
deleted child subtree, even though the ambient label array has slots
for these phantom names.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

def relabelClock (w : RootClockWorld) (Z : ClockSiteLabels) : RootClockWorld := (w.1,Z)

structure LiveLabelsAgree (w : RootClockWorld) (Z : ClockSiteLabels) : Prop where
  rows : ∀ v,rootVariableExists w.1.1 v → Z.1 v = w.2.1 v
  fallback : ∀ v,rootVariableExists w.1.1 v → Z.2 v = w.2.2 v

theorem currentPath_existsClause (w : RootClockWorld) (p : ActualHistory) (r : ℕ)
    (e : ActualRootPort) (d : ℕ) :
    pathSupports (trueRoundSeed w p r) (trueRoundFollow w p r) d e →
      rootClauseExists w.1.1 e.1 := by
  cases d with
  | zero => exact False.elim
  | succ d =>
    rintro (⟨k,hk,_⟩|⟨_,_,k,hk,_⟩) <;> exact hk.1

theorem liveLabels_trueCavityReq {w : RootClockWorld} {Z : ClockSiteLabels}
    (h : LiveLabelsAgree w Z) {p q : ActualHistory} (hp : ∀ e r,p e r = q e r)
    (c : PhysicalRootClause) (j : Fin 3) (hc : rootClauseExists w.1.1 c) :
    trueCavityReq (relabelClock w Z) p c j = trueCavityReq w q c j := by
  funext r b
  unfold trueCavityReq trueProposal relabelClock
  rw [h.rows (namedRootPort c j).1 (namedRootPort_exists hc j)]
  simp only [hp]

theorem liveLabels_helperReady {w : RootClockWorld} {Z : ClockSiteLabels}
    (h : LiveLabelsAgree w Z) {p q : ActualHistory} (hp : ∀ e r,p e r = q e r)
    (r : ℕ) (e : ActualRootPort) (k : Fin 3) :
    helperReady (relabelClock w Z) p r e k = helperReady w q r e k := by
  by_cases hC : rootClauseExists w.1.1 e.1
  · have hrow (j : Fin 3) := h.rows (namedRootPort e.1 j).1 (namedRootPort_exists hC j)
    have hf (j : Fin 3) := h.fallback (namedRootPort e.1 j).1 (namedRootPort_exists hC j)
    have hq (j : Fin 3) := liveLabels_trueCavityReq h hp e.1 j hC
    have hT (j : Fin 3) : trueTie (relabelClock w Z) e.1 j = trueTie w e.1 j := by
      funext t
      unfold trueTie
      change frameBit _ (Z.1 _ t).2 = _
      rw [hrow]
    have hF (j : Fin 3) : trueFallback (relabelClock w Z) e.1 j = trueFallback w e.1 j := by
      unfold trueFallback
      change frameBit _ (Z.2 _) = _
      rw [hf]
    unfold helperReady
    simp only [relabelClock,trueNoHard,trueSoft] at *
    simp only [hq,hT,hF]
  · unfold helperReady relabelClock
    simp only [hC,false_and]

theorem liveLabels_currentRound {w : RootClockWorld} {Z : ClockSiteLabels}
    (h : LiveLabelsAgree w Z) {p q : ActualHistory} (hp : ∀ e r,p e r = q e r)
    (r : ℕ) (e : ActualRootPort) :
    trueRound (relabelClock w Z) p r e = trueRound w q r e := by
  let z := relabelClock w Z
  have follow (s e : ActualRootPort) :
      trueRoundFollow z p r s e ↔ trueRoundFollow w q r s e := by
    unfold trueRoundFollow
    simp only [z,liveLabels_helperReady h hp]
  have seed (e : ActualRootPort) :
      trueRoundSeed z p r e ↔ trueRoundSeed w q r e := by
    by_cases hC : rootClauseExists w.1.1 e.1
    · have hP (k : Fin 3) :
          trueProposal z (namedRootPort e.1 k).1 r (frameBit (namedRootPort e.1 k).2 false) =
            trueProposal w (namedRootPort e.1 k).1 r (frameBit (namedRootPort e.1 k).2 false) := by
        unfold trueProposal z relabelClock
        rw [h.rows (namedRootPort e.1 k).1 (namedRootPort_exists hC k)]
      unfold trueRoundSeed
      simp only [hP,z,liveLabels_helperReady h hp]
    · constructor
      · rintro ⟨k,hk,_⟩; exact (hC hk.1).elim
      · rintro ⟨k,hk,_⟩; exact (hC hk.1).elim
  change (OrderHom.lfp (routeRound (trueRoundSeed z p r) (trueRoundFollow z p r))) e = _
  rw [show trueRoundSeed z p r = trueRoundSeed w q r from funext (fun e => propext (seed e)),
    show trueRoundFollow z p r = trueRoundFollow w q r from funext (fun s => funext (fun e => propext (follow s e)))]
  rfl

theorem liveLabels_clockHistory {w : RootClockWorld} {Z : ClockSiteLabels}
    (h : LiveLabelsAgree w Z) (L : ℕ) (e : ActualRootPort) (r : ℕ) :
    actualClockHistory (relabelClock w Z) L e r = actualClockHistory w L e r := by
  induction L generalizing e r with
  | zero => rfl
  | succ L ih =>
    by_cases hr : r=L
    · subst r
      rw [actualClockHistory_writes,actualClockHistory_writes]
      exact liveLabels_currentRound h ih L e
    · rw [actualClockHistory_preserves _ _ _ hr,actualClockHistory_preserves _ _ _ hr]
      exact ih e r

theorem liveLabels_rootQuery {w : RootClockWorld} {Z : ClockSiteLabels}
    (h : LiveLabelsAgree w Z) (i : Fin 3) (L : ℕ) :
    trueCavityReq (relabelClock w Z) (actualClockHistory (relabelClock w Z) L) none i =
      trueCavityReq w (actualClockHistory w L) none i :=
  liveLabels_trueCavityReq h (liveLabels_clockHistory h L) none i trivial

#print axioms liveLabels_clockHistory
#print axioms liveLabels_rootQuery
end Response.SATModel.EnergyBridge
