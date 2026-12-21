module

public import SATEnergyActualCountableMicrobatch
@[expose] public section

/-!
# The actual microbatch on the rooted random formula is measurable

The present round is solved from finite successful paths using the
frozen earlier rounds. Measurability follows from those one-predecessor
queries, not from a presumed finite bound on the size of a reachable
component.
-/
noncomputable section
open scoped Classical
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge

section Clock
variable {Ω : Type} [MeasurableSpace Ω] (q : Ω → BinaryRequests)

theorem firstClock_le_iff (L k : ℕ) (req : BinaryRequests) :
    firstClock L req ≤ k ↔ L ≤ k ∨ ∃ r,r<L ∧ r≤k ∧ HasRequest req r := by
  constructor
  · intro hk
    by_cases h : L ≤ k
    · exact Or.inl h
    · have hL := lt_of_le_of_lt hk (lt_of_not_ge h)
      exact Or.inr ⟨_,hL,hk,firstClock_requests hL⟩
  · rintro (h|⟨r,hr,hk,hq⟩)
    · exact (firstClock_le L req).trans h
    · exact (firstClock_le_round hr hq).trans hk

theorem firstClock_measurable (L : ℕ) (hq : ∀ r b,Measurable (fun x => q x r b)) :
    Measurable (fun x => firstClock L (q x)) := by
  have hle (k) : Measurable (fun x => firstClock L (q x) ≤ k) := by
    simp_rw [firstClock_le_iff]
    exact measurable_const.or (Measurable.exists (fun r => measurable_const.and
      (measurable_const.and ((hq r false).or (hq r true)))))
  apply measurable_to_countable'
  intro k
  change MeasurableSet {x : Ω | firstClock L (q x) = k}
  rw [measurableSet_setOfPred]
  have hh : (fun x => firstClock L (q x) = k) =
      (fun x => firstClock L (q x) ≤ k ∧ ∀ i : ℕ,i<k → ¬firstClock L (q x) ≤ i) := by
    funext x
    apply propext
    constructor
    · intro h
      simp only [h,le_refl,true_and]
      exact fun i hi hn => (not_lt_of_ge hn) hi
    · rintro ⟨h,h'⟩
      by_contra hne
      exact h' _ (lt_of_le_of_ne h hne) le_rfl
  rw [hh]
  exact (hle k).and (Measurable.forall (fun i => measurable_const.imp (hle i).not))

theorem clockBit_measurable (L : ℕ) (hq : ∀ r b,Measurable (fun x => q x r b))
    (tie : Ω → ℕ → Bool) (ht : ∀ r,Measurable (fun x => tie x r))
    (fallback : Ω → Bool) (hf : Measurable fallback) :
    Measurable (fun x => clockBit L (q x) (tie x) (fallback x)) := by
  have hfirst := firstClock_measurable q L hq
  have hchoose : Measurable (fun p : Ω × ℕ => chooseRequested (q p.1) (tie p.1) p.2) := by
    apply measurable_from_prod_countable_left
    intro r
    exact Measurable.ite (hq r true).setOf
      (Measurable.ite (hq r false).setOf (ht r) measurable_const) measurable_const
  exact Measurable.ite (measurableSet_lt hfirst measurable_const)
    (hchoose.comp (measurable_id.prodMk hfirst)) hf
end Clock

def historyMeasurable (p : RootClockWorld → ActualHistory) : Prop :=
  ∀ e t,Measurable (fun w => p w e t)

theorem trueProposal_measurable (v : PhysicalRootVariable) (r : ℕ) (b : Bool) :
    Measurable (fun w => trueProposal w v r b) := by
  have he : Measurable (fun w : RootClockWorld => (w.2.1 v r).1) :=
    measurable_fst.comp ((measurable_pi_apply r).comp ((measurable_pi_apply v).comp
      (measurable_fst.comp measurable_snd)))
  exact he.eq measurable_const

theorem trueTie_measurable (c : PhysicalRootClause) (j : Fin 3) (r : ℕ) :
    Measurable (fun w => trueTie w c j r) := by
  have h : Measurable (fun w : RootClockWorld => (w.2.1 (namedRootPort c j).1 r).2) :=
    measurable_snd.comp ((measurable_pi_apply r).comp ((measurable_pi_apply (namedRootPort c j).1).comp
      (measurable_fst.comp measurable_snd)))
  exact (Measurable.of_discrete (f := frameBit (namedRootPort c j).2)).comp h

theorem trueFallback_measurable (c : PhysicalRootClause) (j : Fin 3) :
    Measurable (fun w => trueFallback w c j) :=
  (Measurable.of_discrete (f := frameBit (namedRootPort c j).2)).comp
    ((measurable_pi_apply (namedRootPort c j).1).comp (measurable_snd.comp measurable_snd))

theorem trueCavityReq_measurable (p : RootClockWorld → ActualHistory) (hp : historyMeasurable p)
    (c : PhysicalRootClause) (j : Fin 3) (r : ℕ) (b : Bool) :
    Measurable (fun w => trueCavityReq w (p w) c j r b) :=
  (trueProposal_measurable (namedRootPort c j).1 r _).or
    (Measurable.exists (fun e => measurable_const.and (hp e r)))

theorem trueSoft_measurable (c : PhysicalRootClause) (j : Fin 3) : Measurable (fun w => trueSoft w c j) :=
  ((sceneHardMark_measurable (namedRootPort c j).1).comp measurable_fst).eq measurable_const

theorem trueNoHard_measurable (c : PhysicalRootClause) : Measurable (fun w => trueNoHard w c) := by
  apply Measurable.forall
  intro j
  exact (((sceneHardMark_measurable (namedRootPort c j).1).comp measurable_fst).eq measurable_const).not

theorem helperReady_measurable (p : RootClockWorld → ActualHistory) (hp : historyMeasurable p)
    (r : ℕ) (e : ActualRootPort) (k : Fin 3) :
    Measurable (fun w => helperReady w (p w) r e k) := by
  have hfirst (j : Fin 3) : Measurable (fun w => firstClock r (trueCavityReq w (p w) e.1 j)) :=
    firstClock_measurable _ r (trueCavityReq_measurable p hp e.1 j)
  have hbit (j : Fin 3) : Measurable (fun w =>
      clockBit r (trueCavityReq w (p w) e.1 j) (trueTie w e.1 j) (trueFallback w e.1 j)) :=
    clockBit_measurable _ r (trueCavityReq_measurable p hp e.1 j) _ (trueTie_measurable e.1 j) _
      (trueFallback_measurable e.1 j)
  have hExists : Measurable (fun w : RootClockWorld => rootClauseExists w.1.1 e.1) :=
    (rootClauseExists_measurable e.1).comp (measurable_fst.comp measurable_fst)
  have hEarlier : Measurable (fun w : RootClockWorld =>
      ∀ l,l ≠ k → l ≠ e.2 → trueSoft w e.1 l →
        firstClock r (trueCavityReq w (p w) e.1 l) < r ∧
          clockBit r (trueCavityReq w (p w) e.1 l) (trueTie w e.1 l) (trueFallback w e.1 l) = false) := by
    apply Measurable.forall
    intro l
    have hlt := measurableSet_setOfPred.mp (measurableSet_lt (hfirst l) (measurable_const (a := r)))
    exact measurable_const.imp (measurable_const.imp ((trueSoft_measurable e.1 l).imp
      (hlt.and ((hbit l).eq measurable_const))))
  have hWait := ((hfirst k).eq (measurable_const (a := r))).and hEarlier
  have hHelper := (measurable_const (a := k ≠ e.2)).and ((trueSoft_measurable e.1 k).and hWait)
  exact hExists.and ((trueNoHard_measurable e.1).and ((trueSoft_measurable e.1 e.2).and hHelper))

theorem trueRound_measurable (p : RootClockWorld → ActualHistory) (hp : historyMeasurable p)
    (r : ℕ) (e : ActualRootPort) :
    Measurable (fun w => trueRound w (p w) r e) := by
  refine leastRound_measurable (fun w => trueRoundSeed w (p w) r) (fun w => trueRoundFollow w (p w) r)
    (fun e => Measurable.exists (fun k => (helperReady_measurable p hp r e k).and
      (trueProposal_measurable (namedRootPort e.1 k).1 r _)))
    (fun src e => Measurable.exists (fun k => (helperReady_measurable p hp r e k).and measurable_const)) e

theorem actualClockHistory_measurable (r : ℕ) :
    historyMeasurable (fun w => actualClockHistory w r) := by
  induction r with
  | zero => exact fun e t => measurable_const
  | succ r ih =>
    intro e t
    by_cases ht : t=r
    · subst t
      simpa only [actualClockHistory_writes] using trueRound_measurable _ ih r e
    · simpa only [actualClockHistory_preserves _ _ _ ht] using ih e t

#print axioms firstClock_measurable
#print axioms trueRound_measurable
#print axioms actualClockHistory_measurable
end Response.SATModel.EnergyBridge